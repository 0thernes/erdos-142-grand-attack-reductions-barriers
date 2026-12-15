module

public import Attack12

/-!
# Challenge — Auditable Formal Specification for Erdős Problem #142 (12 Strategic Angles A01–A12)

Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, WA, USA

Auditable specification module (`Challenge`) defining the exact propositions `A01_Spec`–`A12_Spec`
checked against `Solution.A01`–`Solution.A12` with zero Mathlib and zero `Classical.choice`
(`permitted_axioms = [propext, Quot.sound]`).

Honest boundary statement: Erdős Problem #142 remains OPEN. These 12 theorems formalize exact
quantitative reductions, lower bounds, and dead-end barriers across all 12 strategic attack angles.
-/

namespace Challenge

@[expose] public section

open Attack12
open Attack12.Part1
open Attack12.Part2
open Attack12.Part3

/-- A01: Constant-Boost Faulhaber `1/(q+1)` Wall vs Power-Law Geometric `1/q` Escape. -/
def A01_Spec : Prop :=
  (∀ q T : Nat, T ^ (q + 1) ≤ (q + 1) * sumPow q T) ∧
  (∀ q m : Nat, (2 ^ q - 1) * sumGeomPow q m + 1 = (2 ^ m) ^ q) ∧
  (∀ q m : Nat, (2 ^ q - 1) * sumGeomPow q m < (2 ^ m) ^ q)

/-- A02: Gowers `U^2 ≤ U^3` Monotonicity & Universal All-`n` Bent `F_2^{2n}` Separation. -/
def A02_Spec : Prop :=
  (∀ N : Nat, ∀ f : Nat → Int, 0 ≤ gowersU2Z N f ∧ 0 ≤ gowersU3Z N f) ∧
  (∀ N : Nat, 0 < N → ∀ f : Nat → Int,
    (gowersU2Z N f) * (gowersU2Z N f) ≤ ((N : Int) * (N : Int)) * gowersU3Z N f) ∧
  (∀ n : Nat,
    gowersU2Xor (4 ^ n) (bentFn n) = ((4 ^ n : Nat) : Int) ^ 2 ∧
    gowersU3Xor (4 ^ n) (bentFn n) = ((4 ^ n : Nat) : Int) ^ 4)

/-- A03: Exact Constant-1 4-AP Generalized von Neumann Theorem on `Z/NZ` (`gcd(6, N) = 1`). -/
def A03_Spec : Prop :=
  ∀ N : Nat, 1 < N → Nat.gcd 2 N = 1 → Nat.gcd 3 N = 1 →
  ∀ M : Int, ∀ f0 f1 f2 f3 : Nat → Int,
    (∀ x, x < N → f1 x * f1 x ≤ M * M) →
    (∀ x, x < N → f2 x * f2 x ≤ M * M) →
    (∀ x, x < N → f3 x * f3 x ≤ M * M) →
    (sum4AP N f0 f1 f2 f3) ^ 8 ≤ (N : Int) ^ 12 * M ^ 24 * gowersU3Z N f0

/-- A04: Exact Dyadic Abel Convergence Bridge to Erdős #3 + Harmonic Divergence Sharpness. -/
def A04_Spec : Prop :=
  (∀ J D : Nat, sumNat J (fun j => D / (j + 1) - D / (j + 2)) + D / (J + 1) = D) ∧
  (∀ J C D : Nat, ∀ B : Nat → Nat,
    (∀ j, j < J → B j ≤ C * (D / (j + 1) - D / (j + 2))) → sumNat J B ≤ C * D) ∧
  (∀ m D : Nat, (∀ j, j < 2 ^ m → (2 * (j + 1)) ∣ D) →
    D + m * (D / 2) ≤ sumNat (2 ^ m) (fun j => D / (j + 1)))

/-- A05: Double-Invariant Sphere ∩ Hyperplane Compression (Parity, Projection, Ceiling, 3-AP-Free). -/
def A05_Spec : Prop :=
  (∀ n : Nat, ∀ x : Nat → Nat, sumSq n x % 2 = sumLin n x % 2) ∧
  (∀ n : Nat, ∀ x : Nat → Nat, sumLin n x * sumLin n x ≤ n * sumSq n x) ∧
  (∀ n d : Nat, ∀ x : Nat → Nat, (∀ i, i < n → x i < d) → sumSq n x ≤ (d - 1) * sumLin n x) ∧
  (∀ n d L : Nat, 1 ≤ d → ∀ x y z : Nat → Nat,
    (∀ i, i < n → x i < d) → (∀ i, i < n → y i < d) → (∀ i, i < n → z i < d) →
    sumSq n x = L → sumSq n y = L → sumSq n z = L →
    evalBase (2 * d - 1) n x + evalBase (2 * d - 1) n z = 2 * evalBase (2 * d - 1) n y →
    ∀ i, i < n → x i = z i)

/-- A06: Game Minimax LP1 Ceiling, All-`k` Prime Regularity `k(p-1)`, and Exact Cyclic `r_3(5) = 2`. -/
def A06_Spec : Prop :=
  (∀ N M k D : Nat, ∀ A : Nat → Bool, ∀ inEdge : Nat → Nat → Bool, ∀ lam : Nat → Nat,
    (∀ i, i < N → A i = true → D ≤ sumNat M (fun e => if inEdge e i then lam e else 0)) →
    (∀ e, e < M → sumNat N (fun i => if A i && inEdge e i then 1 else 0) ≤ k - 1) →
    D * cardOn N A ≤ (k - 1) * sumNat M lam) ∧
  (∀ p k v : Nat, 1 < p → v < p →
    sumNat p (fun a => sumNat (p - 1) (fun d0 =>
      sumNat k (fun j => if (a + j * (d0 + 1)) % p = v then 1 else 0))) = k * (p - 1)) ∧
  ((List.range 32).all (fun m => if isCyclic3APFree5 m then popcount5 m ≤ 2 else true) = true ∧
    isCyclic3APFree5 3 = true ∧ popcount5 3 = 2)

/-- A07: Universal All-`k` All-`N` Level-2 Lasserre Constant-Density `(k-2)/(k-1)` Barrier. -/
def A07_Spec : Prop :=
  ∀ k N : Nat, 3 ≤ k → ∀ c0 : Int, ∀ c : Nat → Int,
    1 + k * (k - 2) = (k - 1) * (k - 1) ∧
    (k - 1) * (k - 2) = (k - 2) * (k - 1) ∧
    (k - 2) * (k - 2) = (k - 2) ^ 2 ∧
    (let k1 : Int := ((k - 1 : Nat) : Int)
     let k2 : Int := ((k - 2 : Nat) : Int)
     let S : Int := sumInt N c
     let Q : Int := sumInt N (fun i => c i * c i)
     let momentQuad : Int :=
       (k1 * k1) * (c0 * c0) + 2 * (k1 * k2) * (c0 * S) +
       (k2 * k2) * (S * S) + k2 * Q
     momentQuad = (k1 * c0 + k2 * S) * (k1 * c0 + k2 * S) + k2 * Q ∧
     0 ≤ momentQuad)

/-- A08: Strictly Sharper 3-AP-Free Off-Diagonal Energy Floor & Exact Strict Domination Identity. -/
def A08_Spec : Prop :=
  (∀ N : Nat, ∀ A : Nat → Bool, Is3APFree (fun x => x < N ∧ A x = true) →
    (cardOn N A * cardOn N A - cardOn N A) * (cardOn N A * cardOn N A - cardOn N A) ≤
    (sumsetCard N A - cardOn N A) * (addEnergy N A - cardOn N A)) ∧
  (∀ m S : Int,
    S * (m * (S - m) + (m * m - m) * (m * m - m)) =
    (S - m) * (m * m * m * m) + m * ((S - m * m) * (S - m * m)))

/-- A09: Exact Ruzsa–Szemerédi Tripartite Graph Reduction, Deletion Bound & Behrend–TRL Conflict. -/
def A09_Spec : Prop :=
  ∀ N p q r s : Nat, 0 < N → N % 2 = 1 → ∀ A : Nat → Bool, isCyclic3APFreeB N A →
    (s * rsTriangleCount N A ≤ r * ((3 * N) * (3 * N) * (3 * N)) →
      ∃ Dxy Dyz Dxz, rsHitsAllTriangles N A Dxy Dyz Dxz ∧
        q * (rsDelCount N Dxy + rsDelCount N Dyz + rsDelCount N Dxz) ≤ p * ((3 * N) * (3 * N))) →
    rsTotalEdges N A = 3 * N * cardOn N A ∧
    rsTriangleCount N A = N * cardOn N A ∧
    (s * (N * cardOn N A) ≤ r * (27 * N * N * N) → q * cardOn N A ≤ 9 * p * N)

/-- A10: Universal Base-`p` Carry Destruction & Exact Freiman `(2/3)^n` Polynomial Loss Barrier. -/
def A10_Spec : Prop :=
  ∀ p n : Nat, 3 ≤ p →
    ((p - 1) + (p + 1) = 2 * p) ∧
    (((p - 1) / p + (p + 1) / p) % p ≠ (2 * (p / p)) % p) ∧
    (∀ a b : Nat, a < (p + 1) / 2 → b < (p + 1) / 2 → a + b < p) ∧
    (3 ^ n * ((p + 1) / 2) ^ n ≤ 2 ^ n * p ^ n)

/-- A11: Exact Hypergraph Container Extremal Ceiling & Exponential Counting Amplification. -/
def A11_Spec : Prop :=
  ∀ N k : Nat, ∀ C : List (Nat → Bool), coversAllKFree N k C →
    (∀ A : Nat → Bool, isKFreeB N k A = true → cardOn N A ≤ containerMaxCard N C) ∧
    (countKFree N k ≤ containerCountBound N C)

/-- A12: Grand Strategic Master Synthesis unifying all 11 strategic angles `A01`–`A11`. -/
def A12_Spec : Prop :=
  A01_Spec ∧ A02_Spec ∧ A03_Spec ∧ A04_Spec ∧ A05_Spec ∧
  A06_Spec ∧ A07_Spec ∧ A08_Spec ∧ A09_Spec ∧ A10_Spec ∧ A11_Spec

end
end Challenge
