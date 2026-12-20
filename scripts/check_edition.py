# SPDX-License-Identifier: Apache-2.0
"""Check citation fields and tracked Git bytes with Python 3.11+."""
from pathlib import Path
import hashlib
import json
import re
import subprocess
import tomllib

ROOT = Path(__file__).resolve().parents[1]
MANIFEST = "MANIFEST.sha256"


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def read(path):
    return (ROOT / path).read_text(encoding="utf-8")


def git(*args, data=None):
    return subprocess.check_output(["git", *args], input=data, cwd=ROOT)


def inventory():
    # Hash the index blobs to avoid changing evidence with Windows line endings.
    # Check the working tree separately so unstaged edits cannot use a clean index.
    git("diff", "--quiet", "--")
    entries = {}
    for row in git("ls-files", "--stage", "-z").rstrip(b"\0").split(b"\0"):
        meta, raw = row.split(b"\t", 1)
        mode, oid, stage = meta.split()
        check(mode in (b"100644", b"100755") and stage == b"0", "Unexpected Git entry")
        name = raw.decode("utf-8")
        check(name not in entries and "\n" not in name, "Invalid Git path")
        entries[name] = oid
    check(MANIFEST in entries, "Untracked checksum file")
    del entries[MANIFEST]
    blobs = git("cat-file", "--batch", data=b"".join(oid + b"\n" for oid in entries.values()))
    offset = 0
    result = {}
    for name, oid in entries.items():
        stop = blobs.index(b"\n", offset)
        actual, kind, length = blobs[offset:stop].split()
        check(actual == oid and kind == b"blob", "Unexpected Git object")
        start = stop + 1
        offset = start + int(length) + 1
        check(blobs[offset-1:offset] == b"\n", "Truncated blob")
        result[name] = hashlib.sha256(blobs[start:offset-1]).hexdigest()
    check(offset == len(blobs), "Extra Git output")
    return result


def manifest(text, expected):
    seen = {}
    for row in text.splitlines():
        m = re.fullmatch(r"([a-f0-9]{64})  (.+)", row)
        check(m and m[2] not in seen, f"Duplicate or malformed entry {row!r}")
        seen[m[2]] = m[1]
    check(seen.keys() == expected.keys(), f"Path drift {seen.keys() ^ expected.keys()}")
    check(seen == expected, [p for p, h in expected.items() if seen[p] != h])


def field(name):
    values = re.findall("^" + re.escape(name) + r': "([^"\n]+)"\s*$', read("CITATION.cff"), re.M)
    check(len(values) == 1, f"Expected a unique quoted {name}")
    return values[0]


def archive_controls():
    sample = {"test": "1" * 64}
    line = sample["test"] + "  test\n"
    manifest(line, sample)
    for wrong in ("", line * 2, line.replace("test", "other"), line.replace("1", "2")):
        try:
            manifest(wrong, sample)
        except ValueError:
            continue
        raise RuntimeError("Invalid checksum list accepted")


ALLOWED = {"propext", "Quot.sound"}


def parse(text, names):
    pattern = r"'([^'\n]+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]+)\])"
    entries = re.findall(pattern, text)
    check(names and len(set(names)) == len(names), "Invalid expected names")
    check([name for name, _ in entries] == names, "Missing, repeated or unexpected reports")
    check(not re.sub(pattern, "", text).strip(), "Unexpected output from Lean")
    for name, raw in entries:
        deps = [a.strip() for a in raw.split(",")] if raw else []
        check(len(set(deps)) == len(deps) and set(deps) <= ALLOWED, (name, deps))


def controls():
    good = "'A' depends on axioms: [propext,\n Quot.sound]\n"
    parse(good, ["A"])
    for bad in ("", good * 2, good.replace("propext", "Classical.choice"), good.replace("propext", "sorryAx"),
                good.replace("propext", "Unknown.extra"), good + "warning",
                good.replace("'A'", "'B'"), good.replace("propext", "Quot.sound")):
        try:
            parse(bad, ["A"])
        except ValueError:
            continue
        raise RuntimeError("Malformed report accepted")


def verify_edition():
    version = field("version")
    template = json.loads(read(".zenodo.json"))
    lake = tomllib.loads(read("lean/lakefile.toml"))
    check(version == template["version"] == lake["version"] == read("VERSION").strip(),
          "Version labels disagree")
    check(template["publication_date"] == field("date-released"), "Release date changed")
    check(template["title"] == field("title"), "Citation and template titles differ")
    check(field("doi") == "10.5281/zenodo.25266875", "Review the new archive and update its evidence")
    check(field("commit") == "7b65e09dde7ff9c34c52e5d8a5455aedfaed0ef6", "Citation points to another edition")
    check(field("repository-code") == "https://github.com/0thernes/erdos-142-grand-attack-reductions-barriers", "Repository name changed")
    check(field("doi") in read("README.md") and field("commit") in read("README.md"),
          "Missing archive reference")
    check("https://orcid.org/" + template["creators"][0]["orcid"] in read("CITATION.cff"),
          "Creator identifier differs")


def verification_targets():
    names = re.findall(r"^#print axioms (\S+)$", read("lean/VerifyAxioms.lean"), re.M)
    cfg = json.loads(read("lean/comparator.json"))
    targets = cfg["theorem_names"]
    check(len(names) == 34 and len(targets) == 5, "Declaration count")
    check(set(cfg["permitted_axioms"]) == ALLOWED, "Comparator axiom list changed")
    combined = names + targets
    check(len(combined) == len(set(combined)), "Duplicate declaration")
    fingerprint = hashlib.sha256("\n".join(combined).encode()).hexdigest()
    check(fingerprint == "1af20f9e0a8c5ad775f93d1ccb320a0a088ce4c723833f7deb7cffda43a65ca0", "Review the changed list of declarations")
    return names, targets


def verify_reports():
    from tempfile import TemporaryDirectory
    names, targets = verification_targets()

    def run(path, expected):
        cmd = ["lake", "env", "lean", "-DwarningAsError=true", str(path)]
        p = subprocess.run(cmd, cwd=ROOT / "lean", encoding="utf8", stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT)
        print(p.stdout)
        check(p.returncode == 0, f"Lean exited with status {p.returncode}")
        parse(p.stdout, expected)

    run("VerifyAxioms.lean", names)
    with TemporaryDirectory() as temp:
        script = Path(temp) / "CheckPalomar.lean"
        script.write_text("import PalomarSolution\n" +
                          "".join(f"#print axioms {n}\n" for n in targets), encoding="utf8")
        run(script, targets)
    print(f"Verified {len(names)} core and {len(targets)} comparator dependency reports.")


if __name__ == "__main__":
    archive_controls()
    controls()
    verify_edition()
    hashes = inventory()
    manifest(read(MANIFEST), hashes)
    print(f"Verified {len(hashes)} tracked Git file digests.")
    verify_reports()
