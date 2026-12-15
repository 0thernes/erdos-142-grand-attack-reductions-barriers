module

public import Attack12.Core
public import Attack12.Part1_AnalyticGowers
public import Attack12.Part2_LowerBoundsGameSDP

/-!
# Attack12.Part3_RemovalPolyContainersMaster — Angles A09–A12 (Ruzsa-Szemerédi, Carry Loss, Containers, Master Synthesis)

Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, WA, USA

Zero-Mathlib, 100% choice-free (`[propext, Quot.sound]`) Lean 4.35.0 formalizations:
  - A09: Exact Ruzsa–Szemerédi Tripartite Graph (`|E| = 3 N |A|`, `#Tri = N |A|`, exact edge-disjointness,
         minimum triangle-deletion lower bound `≥ N |A|`, and exact TRL ⇒ Roth reduction & Behrend conflict).
  - A10: Universal Base-`p` (`p ≥ 3`) Carry Destruction on `(p-1, p, p+1)` & Exact Freiman No-Carry
         Polynomial Density Loss Barrier `3^n * ((p+1)/2)^n ≤ 2^n * p^n` (density `≤ (2/3)^n`).
  - A11: Exact Hypergraph Container Extremal Ceiling (`|A| ≤ max_{c ∈ C} |c|`) & Exponential Counting
         Amplification (`countKFree N k ≤ ∑_{c ∈ C} 2^{|c|}`) via exact bitmask subset counting.
  - A12: Grand Strategic Master Synthesis unifying all 11 strategic angles `A01`–`A11`.
-/

namespace Attack12.Part3

@[expose] public section

open Attack12
open Attack12.Part1
open Attack12.Part2

-- ============================================================================
-- A09: Exact Ruzsa–Szemerédi Tripartite Graph & Behrend-vs-TRL Conflict
-- ============================================================================

/-- Cyclic 3-AP-free predicate on `{0, ..., N-1}` for `Bool` indicators. -/
def isCyclic3APFreeB (N : Nat) (A : Nat → Bool) : Prop :=
  ∀ x y z : Nat, x < N → y < N → z < N →
    A x = true → A y = true → A z = true →
    (x + z) % N = (2 * y) % N → x = y ∧ y = z

/-- Odd-modulus multiplicative inverse of 2: `halfMod N = (N + 1) / 2` obeys `2 * halfMod N = N + 1`. -/
def halfMod (N : Nat) : Nat := (N + 1) / 2

theorem two_mul_halfMod_eq (N : Nat) (hodd : N % 2 = 1) :
    2 * halfMod N = N + 1 := by
  unfold halfMod; omega

/-- Ruzsa–Szemerédi tripartite graph edges on `X × Y`, `Y × Z`, `X × Z` (each part `{0, ..., N-1}`). -/
def rsEdgeXY (N : Nat) (A : Nat → Bool) (x y : Nat) : Bool :=
  A (subMod N y x)

def rsEdgeYZ (N : Nat) (A : Nat → Bool) (y z : Nat) : Bool :=
  A (subMod N z y)

def rsEdgeXZ (N : Nat) (A : Nat → Bool) (x z : Nat) : Bool :=
  A ((subMod N z x * halfMod N) % N)

def rsIsTriangle (N : Nat) (A : Nat → Bool) (x y z : Nat) : Bool :=
  rsEdgeXY N A x y && rsEdgeYZ N A y z && rsEdgeXZ N A x z

def rsEdgeCountXY (N : Nat) (A : Nat → Bool) : Nat :=
  sumNat N (fun x => sumNat N (fun y => if rsEdgeXY N A x y then 1 else 0))

def rsEdgeCountYZ (N : Nat) (A : Nat → Bool) : Nat :=
  sumNat N (fun y => sumNat N (fun z => if rsEdgeYZ N A y z then 1 else 0))

def rsEdgeCountXZ (N : Nat) (A : Nat → Bool) : Nat :=
  sumNat N (fun x => sumNat N (fun z => if rsEdgeXZ N A x z then 1 else 0))

def rsTotalEdges (N : Nat) (A : Nat → Bool) : Nat :=
  rsEdgeCountXY N A + rsEdgeCountYZ N A + rsEdgeCountXZ N A

def rsTriangleCount (N : Nat) (A : Nat → Bool) : Nat :=
  sumNat N (fun x => sumNat N (fun y => sumNat N (fun z =>
    if rsIsTriangle N A x y z then 1 else 0)))

def rsDelCount (N : Nat) (D : Nat → Nat → Bool) : Nat :=
  sumNat N (fun u => sumNat N (fun v => if D u v then 1 else 0))

def rsHitsAllTriangles (N : Nat) (A : Nat → Bool)
    (Dxy Dyz Dxz : Nat → Nat → Bool) : Prop :=
  ∀ x y z : Nat, x < N → y < N → z < N →
    rsIsTriangle N A x y z = true →
    Dxy x y = true ∨ Dyz y z = true ∨ Dxz x z = true

private theorem subMod_add_subMod_mod {N : Nat} (hN : 0 < N) (x y z : Nat) :
    (subMod N y x + subMod N z y) % N = subMod N z x := by
  have hlt : subMod N z x < N := subMod_lt hN z x
  rw [← Nat.mod_eq_of_lt hlt]
  apply mod_eq_of_int_emod_eq
  rw [Int.natCast_add, Int.add_emod, int_subMod_emod hN y x, int_subMod_emod hN z y,
      ← Int.add_emod, int_subMod_emod hN z x]
  congr 1; omega

private theorem two_mul_subMod_halfMod {N : Nat} (hN : 0 < N) (hodd : N % 2 = 1) (x z : Nat) :
    (2 * ((subMod N z x * halfMod N) % N)) % N = subMod N z x := by
  have hs : subMod N z x < N := subMod_lt hN z x
  calc (2 * ((subMod N z x * halfMod N) % N)) % N
    _ = (2 * (subMod N z x * halfMod N)) % N := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    _ = (subMod N z x * (2 * halfMod N)) % N := by
        rw [← Nat.mul_assoc, Nat.mul_comm 2 (subMod N z x), Nat.mul_assoc]
    _ = (subMod N z x * (N + 1)) % N := by
        rw [two_mul_halfMod_eq N hodd]
    _ = (subMod N z x + subMod N z x * N) % N := by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    _ = subMod N z x % N := Nat.add_mul_mod_self_right _ _ _
    _ = subMod N z x := Nat.mod_eq_of_lt hs

private theorem subMod_add_left_cancel {N x a : Nat} (hN : 0 < N) (ha : a < N) :
    subMod N ((x + a) % N) x = a := by
  rw [Nat.add_comm x a]
  exact subMod_add_cancel hN ha

private theorem add_left_subMod_cancel {N x y : Nat} (hN : 0 < N) (hy : y < N) :
    (x + subMod N y x) % N = y := by
  rw [Nat.add_comm x (subMod N y x)]
  exact add_subMod_cancel hN hy

private theorem subMod_two_mul_half {N x a : Nat} (hN : 0 < N) (ha : a < N) (hodd : N % 2 = 1) :
    (subMod N ((x + 2 * a) % N) x * halfMod N) % N = a := by
  have hs : subMod N ((x + 2 * a) % N) x = (2 * a) % N := by
    apply subMod_eq_of_int_emod hN
    rw [Int.natCast_emod, Int.sub_emod, Int.emod_emod, ← Int.sub_emod, Int.natCast_add]
    congr 1; omega
  rw [hs]
  calc ((2 * a) % N * halfMod N) % N
    _ = (2 * a * halfMod N) % N := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    _ = (a * (2 * halfMod N)) % N := by rw [Nat.mul_comm 2 a, Nat.mul_assoc]
    _ = (a * (N + 1)) % N := by rw [two_mul_halfMod_eq N hodd]
    _ = (a + a * N) % N := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    _ = a % N := Nat.add_mul_mod_self_right _ _ _
    _ = a := Nat.mod_eq_of_lt ha

/-- Every triangle in `G_{N,A}` is a canonical diagonal triangle `(x, (x+a)%N, (x+2a)%N)` with `a ∈ A`. -/
theorem a09_rs_triangle_characterization (N : Nat) (hN : 0 < N) (hodd : N % 2 = 1)
    (A : Nat → Bool) (hfree : isCyclic3APFreeB N A)
    (x y z : Nat) (_hx : x < N) (hy : y < N) (hz : z < N) :
    rsIsTriangle N A x y z = true ↔
      ∃ a : Nat, a < N ∧ A a = true ∧ y = (x + a) % N ∧ z = (x + 2 * a) % N := by
  constructor
  · intro htri
    unfold rsIsTriangle rsEdgeXY rsEdgeYZ rsEdgeXZ at htri
    have hxy : A (subMod N y x) = true := by
      cases h1 : A (subMod N y x) <;> simp_all
    have hyz : A (subMod N z y) = true := by
      cases h2 : A (subMod N z y) <;> simp_all
    have hxz : A ((subMod N z x * halfMod N) % N) = true := by
      cases h3 : A ((subMod N z x * halfMod N) % N) <;> simp_all
    let a := subMod N y x
    let b := subMod N z y
    let c := (subMod N z x * halfMod N) % N
    have ha_lt : a < N := subMod_lt hN y x
    have hb_lt : b < N := subMod_lt hN z y
    have hc_lt : c < N := Nat.mod_lt _ hN
    have hap : (a + b) % N = (2 * c) % N := by
      dsimp only [a, b, c]
      rw [subMod_add_subMod_mod hN x y z, two_mul_subMod_halfMod hN hodd x z]
    have ⟨hac, hcb⟩ := hfree a c b ha_lt hc_lt hb_lt hxy hxz hyz hap
    have hab : a = b := by rw [hac, hcb]
    refine ⟨a, ha_lt, hxy, ?_, ?_⟩
    · exact (add_left_subMod_cancel hN hy).symm
    · have hy_eq : y = (x + a) % N := (add_left_subMod_cancel hN hy).symm
      have hz_eq : z = (y + b) % N := (add_left_subMod_cancel hN hz).symm
      rw [hz_eq, hy_eq, ← hab]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have h2a : x + a + a = x + 2 * a := by omega
      rw [h2a]
  · rintro ⟨a, ha_lt, hAa, rfl, rfl⟩
    have hxy : subMod N ((x + a) % N) x = a := subMod_add_left_cancel hN ha_lt
    have hyz : subMod N ((x + 2 * a) % N) ((x + a) % N) = a := by
      have h2a : (x + 2 * a) % N = ((x + a) % N + a) % N := by
        rw [Nat.add_mod ((x + a) % N), Nat.mod_mod, ← Nat.add_mod]
        have : x + a + a = x + 2 * a := by omega
        rw [this]
      rw [h2a]
      exact subMod_add_left_cancel hN ha_lt
    have hxz : (subMod N ((x + 2 * a) % N) x * halfMod N) % N = a :=
      subMod_two_mul_half hN ha_lt hodd
    unfold rsIsTriangle rsEdgeXY rsEdgeYZ rsEdgeXZ
    rw [hxy, hyz, hxz, hAa]; rfl

/-- Exact edge-disjointness of all triangles in `G_{N,A}`: sharing ANY edge forces identity. -/
theorem a09_rs_edge_disjoint_triangles (N : Nat) (hN : 0 < N) (hodd : N % 2 = 1)
    (A : Nat → Bool) (hfree : isCyclic3APFreeB N A)
    (x1 y1 z1 x2 y2 z2 : Nat)
    (hx1 : x1 < N) (hy1 : y1 < N) (hz1 : z1 < N)
    (hx2 : x2 < N) (hy2 : y2 < N) (hz2 : z2 < N)
    (ht1 : rsIsTriangle N A x1 y1 z1 = true) (ht2 : rsIsTriangle N A x2 y2 z2 = true) :
    ((x1 = x2 ∧ y1 = y2) ∨ (y1 = y2 ∧ z1 = z2) ∨ (x1 = x2 ∧ z1 = z2)) →
      x1 = x2 ∧ y1 = y2 ∧ z1 = z2 := by
  have ⟨a1, ha1, _, hy1e, hz1e⟩ :=
    (a09_rs_triangle_characterization N hN hodd A hfree x1 y1 z1 hx1 hy1 hz1).mp ht1
  have ⟨a2, ha2, _, hy2e, hz2e⟩ :=
    (a09_rs_triangle_characterization N hN hodd A hfree x2 y2 z2 hx2 hy2 hz2).mp ht2
  rintro (⟨rfl, hy_eq⟩ | ⟨hy_eq, hz_eq⟩ | ⟨rfl, hz_eq⟩)
  · have ha : a1 = a2 := by
      have h1 := subMod_add_left_cancel (x := x1) hN ha1
      have h2 := subMod_add_left_cancel (x := x1) hN ha2
      rw [← hy1e, hy_eq, hy2e] at h1; omega
    exact ⟨rfl, hy_eq, by rw [hz1e, hz2e, ha]⟩
  · have ha : a1 = a2 := by
      have h1 : subMod N z1 y1 = a1 := by
        rw [hz1e, hy1e]
        have h2a : (x1 + 2 * a1) % N = ((x1 + a1) % N + a1) % N := by
          rw [Nat.add_mod ((x1 + a1) % N), Nat.mod_mod, ← Nat.add_mod]
          have : x1 + a1 + a1 = x1 + 2 * a1 := by omega
          rw [this]
        rw [h2a]
        exact subMod_add_left_cancel hN ha1
      have h2 : subMod N z2 y2 = a2 := by
        rw [hz2e, hy2e]
        have h2a : (x2 + 2 * a2) % N = ((x2 + a2) % N + a2) % N := by
          rw [Nat.add_mod ((x2 + a2) % N), Nat.mod_mod, ← Nat.add_mod]
          have : x2 + a2 + a2 = x2 + 2 * a2 := by omega
          rw [this]
        rw [h2a]
        exact subMod_add_left_cancel hN ha2
      rw [hy_eq, hz_eq] at h1; omega
    have hx : x1 = x2 := by
      have h1 : subMod N y1 a1 = x1 := by
        rw [hy1e]; exact subMod_add_cancel hN hx1
      have h2 : subMod N y2 a2 = x2 := by
        rw [hy2e]; exact subMod_add_cancel hN hx2
      rw [hy_eq, ha] at h1; omega
    exact ⟨hx, hy_eq, hz_eq⟩
  · have ha : a1 = a2 := by
      have h1 := subMod_two_mul_half (x := x1) hN ha1 hodd
      have h2 := subMod_two_mul_half (x := x1) hN ha2 hodd
      rw [← hz1e, hz_eq, hz2e] at h1; omega
    exact ⟨rfl, by rw [hy1e, hy2e, ha], hz_eq⟩

private theorem sumNat_subMod_eq (N x : Nat) (hN : 0 < N) (f : Nat → Nat) :
    sumNat N (fun y => f (subMod N y x)) = sumNat N f :=
  sumNat_bij (N := N) (fun y => subMod N y x) (fun a => (x + a) % N) f
    (fun y _ => subMod_lt hN y x)
    (fun _ _ => Nat.mod_lt _ hN)
    (fun _ hy => add_left_subMod_cancel hN hy)
    (fun _ ha => subMod_add_left_cancel hN ha)

private theorem sumNat_addMod_eq (N x : Nat) (hN : 0 < N) (f : Nat → Nat) :
    sumNat N (fun a => f ((x + a) % N)) = sumNat N f :=
  sumNat_bij (N := N) (fun a => (x + a) % N) (fun y => subMod N y x) f
    (fun _ _ => Nat.mod_lt _ hN)
    (fun y _ => subMod_lt hN y x)
    (fun _ ha => subMod_add_left_cancel hN ha)
    (fun _ hy => add_left_subMod_cancel hN hy)

private theorem add_two_mul_subMod_half {N x z : Nat} (hN : 0 < N) (hodd : N % 2 = 1) (hz : z < N) :
    (x + 2 * ((subMod N z x * halfMod N) % N)) % N = z := by
  have h1 : (2 * ((subMod N z x * halfMod N) % N)) % N = subMod N z x :=
    two_mul_subMod_halfMod hN hodd x z
  have h2 : (x + 2 * ((subMod N z x * halfMod N) % N)) % N =
      (x + (2 * ((subMod N z x * halfMod N) % N)) % N) % N := by
    rw [Nat.add_mod x (2 * _), Nat.add_mod x ((2 * _) % N), Nat.mod_mod]
  rw [h2, h1]
  exact add_left_subMod_cancel hN hz

private theorem sumNat_subMod_half_eq (N x : Nat) (hN : 0 < N) (hodd : N % 2 = 1) (f : Nat → Nat) :
    sumNat N (fun z => f ((subMod N z x * halfMod N) % N)) = sumNat N f :=
  sumNat_bij (N := N)
    (fun z => (subMod N z x * halfMod N) % N)
    (fun a => (x + 2 * a) % N)
    f
    (fun _ _ => Nat.mod_lt _ hN)
    (fun _ _ => Nat.mod_lt _ hN)
    (fun _ hz => add_two_mul_subMod_half hN hodd hz)
    (fun _ ha => subMod_two_mul_half hN ha hodd)

private theorem sumNat_addTwoMod_eq (N x : Nat) (hN : 0 < N) (hodd : N % 2 = 1) (f : Nat → Nat) :
    sumNat N (fun a => f ((x + 2 * a) % N)) = sumNat N f :=
  sumNat_bij (N := N)
    (fun a => (x + 2 * a) % N)
    (fun z => (subMod N z x * halfMod N) % N)
    f
    (fun _ _ => Nat.mod_lt _ hN)
    (fun _ _ => Nat.mod_lt _ hN)
    (fun _ ha => subMod_two_mul_half hN ha hodd)
    (fun _ hz => add_two_mul_subMod_half hN hodd hz)

/-- Exact edge count `|E(G_{N,A})| = 3 * N * |A|`. -/
theorem a09_rs_exact_edge_count (N : Nat) (hN : 0 < N) (hodd : N % 2 = 1) (A : Nat → Bool) :
    rsTotalEdges N A = 3 * N * cardOn N A := by
  have hxy : rsEdgeCountXY N A = N * cardOn N A := by
    unfold rsEdgeCountXY rsEdgeXY cardOn
    rw [sumNat_congr (fun x _ => sumNat_subMod_eq N x hN (fun a => if A a then 1 else 0))]
    exact sumNat_const N _
  have hyz : rsEdgeCountYZ N A = N * cardOn N A := by
    unfold rsEdgeCountYZ rsEdgeYZ cardOn
    rw [sumNat_congr (fun y _ => sumNat_subMod_eq N y hN (fun a => if A a then 1 else 0))]
    exact sumNat_const N _
  have hxz : rsEdgeCountXZ N A = N * cardOn N A := by
    unfold rsEdgeCountXZ rsEdgeXZ cardOn
    rw [sumNat_congr (fun x _ => sumNat_subMod_half_eq N x hN hodd (fun a => if A a then 1 else 0))]
    exact sumNat_const N _
  unfold rsTotalEdges
  rw [hxy, hyz, hxz]
  rw [Nat.mul_assoc]
  have h3 : 3 * (N * cardOn N A) = N * cardOn N A + N * cardOn N A + N * cardOn N A := by omega
  rw [h3]

/-- Exact triangle count `#Triangles(G_{N,A}) = N * |A|`. -/
theorem a09_rs_exact_triangle_count (N : Nat) (hN : 0 < N) (hodd : N % 2 = 1)
    (A : Nat → Bool) (hfree : isCyclic3APFreeB N A) :
    rsTriangleCount N A = N * cardOn N A := by
  unfold rsTriangleCount
  have houter : ∀ x, x < N →
      sumNat N (fun y => sumNat N (fun z => if rsIsTriangle N A x y z then 1 else 0)) =
      cardOn N A := by
    intro x hx
    have hinner : ∀ y, y < N →
        sumNat N (fun z => if rsIsTriangle N A x y z then 1 else 0) =
        if A (subMod N y x) then 1 else 0 := by
      intro y hy
      let a := subMod N y x
      have ha_lt : a < N := subMod_lt hN y x
      cases hAa : A a
      · rw [sumNat_congr (g := fun _ => 0) (fun z _ => by
          have hfalse : rsIsTriangle N A x y z = false := by
            unfold rsIsTriangle rsEdgeXY; simp only [a] at hAa; rw [hAa]; rfl
          simp [hfalse])]
        rw [sumNat_const]; simp
      · have hcz : sumNat N (fun z => if rsIsTriangle N A x y z then 1 else 0) =
            sumNat N (fun z => if z = (x + 2 * a) % N then 1 else 0) := by
          refine sumNat_congr (fun z hz => ?_)
          by_cases hzeq : z = (x + 2 * a) % N
          · have htri : rsIsTriangle N A x y z = true :=
              (a09_rs_triangle_characterization N hN hodd A hfree x y z hx hy hz).mpr
                ⟨a, ha_lt, hAa, (add_left_subMod_cancel hN hy).symm, hzeq⟩
            rw [htri]; simp [hzeq]
          · have htri : rsIsTriangle N A x y z = false := by
              cases ht : rsIsTriangle N A x y z
              · rfl
              · exfalso
                have ⟨a', ha', _, hy', hz'⟩ :=
                  (a09_rs_triangle_characterization N hN hodd A hfree x y z hx hy hz).mp ht
                have haeq : a = a' := by
                  dsimp only [a]; rw [hy']; exact subMod_add_left_cancel hN ha'
                rw [haeq] at hzeq; exact hzeq hz'
            rw [htri]; simp [hzeq]
        rw [hcz, sumNat_single (Nat.mod_lt _ hN) 1]; simp
    rw [sumNat_congr hinner]
    exact sumNat_subMod_eq N x hN (fun a => if A a then 1 else 0)
  rw [sumNat_congr houter, sumNat_const]

/-- Exact Triangle-Deletion Lower Bound: destroying all triangles of `G_{N,A}` requires at least `N * |A|` edges. -/
theorem a09_rs_triangle_deletion_lower_bound (N : Nat) (hN : 0 < N) (hodd : N % 2 = 1)
    (A : Nat → Bool) (hfree : isCyclic3APFreeB N A)
    (Dxy Dyz Dxz : Nat → Nat → Bool)
    (hhits : rsHitsAllTriangles N A Dxy Dyz Dxz) :
    N * cardOn N A ≤ rsDelCount N Dxy + rsDelCount N Dyz + rsDelCount N Dxz := by
  have hpt : ∀ x, x < N → ∀ a, a < N →
      (if A a then 1 else 0) ≤
      (if Dxy x ((x + a) % N) then 1 else 0) +
      (if Dyz ((x + a) % N) ((x + 2 * a) % N) then 1 else 0) +
      (if Dxz x ((x + 2 * a) % N) then 1 else 0) := by
    intro x hx a ha
    cases hAa : A a
    · simp
    · have hy_lt : (x + a) % N < N := Nat.mod_lt _ hN
      have hz_lt : (x + 2 * a) % N < N := Nat.mod_lt _ hN
      have htri : rsIsTriangle N A x ((x + a) % N) ((x + 2 * a) % N) = true :=
        (a09_rs_triangle_characterization N hN hodd A hfree x ((x + a) % N) ((x + 2 * a) % N)
          hx hy_lt hz_lt).mpr ⟨a, ha, hAa, rfl, rfl⟩
      rcases hhits x ((x + a) % N) ((x + 2 * a) % N) hx hy_lt hz_lt htri with h1 | h2 | h3
      · simp only [h1, ite_true]; omega
      · simp only [h2, ite_true]; omega
      · simp only [h3, ite_true]; omega
  have hsum : sumNat N (fun _ => cardOn N A) ≤
      sumNat N (fun x => sumNat N (fun a => if Dxy x ((x + a) % N) then 1 else 0)) +
      sumNat N (fun x => sumNat N (fun a => if Dyz ((x + a) % N) ((x + 2 * a) % N) then 1 else 0)) +
      sumNat N (fun x => sumNat N (fun a => if Dxz x ((x + 2 * a) % N) then 1 else 0)) := by
    rw [← sumNat_add, ← sumNat_add]
    refine sumNat_le (fun x hx => ?_)
    unfold cardOn
    rw [← sumNat_add, ← sumNat_add]
    exact sumNat_le (fun a ha => hpt x hx a ha)
  rw [sumNat_const] at hsum
  have h1 : sumNat N (fun x => sumNat N (fun a => if Dxy x ((x + a) % N) then 1 else 0)) =
      rsDelCount N Dxy :=
    sumNat_congr (fun x _ => sumNat_addMod_eq N x hN (fun y => if Dxy x y then 1 else 0))
  have h2 : sumNat N (fun x => sumNat N (fun a => if Dyz ((x + a) % N) ((x + 2 * a) % N) then 1 else 0)) =
      rsDelCount N Dyz := by
    rw [sumNat_swap]
    have hstep : sumNat N (fun a => sumNat N (fun x =>
        if Dyz ((x + a) % N) ((x + 2 * a) % N) then 1 else 0)) =
        sumNat N (fun a => sumNat N (fun y => if Dyz y ((y + a) % N) then 1 else 0)) := by
      refine sumNat_congr (fun a _ => ?_)
      have hre : ∀ x, x < N → (x + 2 * a) % N = ((a + x) % N + a) % N := by
        intro x _
        rw [Nat.add_mod ((a + x) % N), Nat.mod_mod, ← Nat.add_mod]
        have : a + x + a = x + 2 * a := by omega
        rw [this]
      rw [sumNat_congr (fun x hx => by rw [hre x hx, Nat.add_comm x a])]
      exact sumNat_addMod_eq N a hN (fun y => if Dyz y ((y + a) % N) then 1 else 0)
    rw [hstep, sumNat_swap]
    exact sumNat_congr (fun y _ => sumNat_addMod_eq N y hN (fun z => if Dyz y z then 1 else 0))
  have h3 : sumNat N (fun x => sumNat N (fun a => if Dxz x ((x + 2 * a) % N) then 1 else 0)) =
      rsDelCount N Dxz :=
    sumNat_congr (fun x _ => sumNat_addTwoMod_eq N x hN hodd (fun z => if Dxz x z then 1 else 0))
  rw [h1, h2, h3] at hsum
  exact hsum

/-- A09 (Main Theorem): Exact Ruzsa–Szemerédi Triangle-Removal ⇒ Roth Reduction & Behrend Conflict.
    For odd `N > 0`, cyclic 3-AP-free `A ⊆ {0,...,N-1}`, and rational TRL parameters `(ε = p/q, δ = r/s)`:
    (1) `|E(G_{N,A})| = 3 N |A|`, `#Triangles = N |A|`;
    (2) If a Triangle Removal Lemma holds at `(p/q, r/s)` on `V = 3N` vertices AND
        `s * (N * |A|) ≤ r * (27 N^3)`, then `q * |A| ≤ 9 * p * N`
        (contrapositively, Behrend density `q * |A| > 9 * p * N` forces `δ < |A| / (27 N^2)`!). -/
theorem a09_ruzsa_szemeredi_trl_conflict (N p q r s : Nat) (hN : 0 < N) (hodd : N % 2 = 1)
    (A : Nat → Bool) (hfree : isCyclic3APFreeB N A)
    (htrl : s * rsTriangleCount N A ≤ r * ((3 * N) * (3 * N) * (3 * N)) →
      ∃ Dxy Dyz Dxz, rsHitsAllTriangles N A Dxy Dyz Dxz ∧
        q * (rsDelCount N Dxy + rsDelCount N Dyz + rsDelCount N Dxz) ≤ p * ((3 * N) * (3 * N))) :
    rsTotalEdges N A = 3 * N * cardOn N A ∧
    rsTriangleCount N A = N * cardOn N A ∧
    (s * (N * cardOn N A) ≤ r * (27 * N * N * N) → q * cardOn N A ≤ 9 * p * N) := by
  have hedge := a09_rs_exact_edge_count N hN hodd A
  have htri := a09_rs_exact_triangle_count N hN hodd A hfree
  refine ⟨hedge, htri, ?_⟩
  intro hdens
  have h3sq : (3 * N) * (3 * N) = 9 * N * N := by
    rw [Nat.mul_assoc, ← Nat.mul_assoc N 3 N, Nat.mul_comm N 3,
        Nat.mul_assoc 3 N N, ← Nat.mul_assoc, ← Nat.mul_assoc]
  have h3cube : (3 * N) * (3 * N) * (3 * N) = 27 * N * N * N := by
    rw [h3sq]
    calc (9 * N * N) * (3 * N)
      _ = ((9 * N * N) * 3) * N := by rw [← Nat.mul_assoc]
      _ = (3 * (9 * N * N)) * N := by rw [Nat.mul_comm (9 * N * N) 3]
      _ = ((3 * 9) * N * N) * N := by rw [← Nat.mul_assoc 3 (9 * N) N, ← Nat.mul_assoc 3 9 N]
      _ = 27 * N * N * N := rfl
  have htrl_hyp : s * rsTriangleCount N A ≤ r * ((3 * N) * (3 * N) * (3 * N)) := by
    rw [htri, h3cube]; exact hdens
  rcases htrl htrl_hyp with ⟨Dxy, Dyz, Dxz, hhits, hdel_ub⟩
  have hdel_lb := a09_rs_triangle_deletion_lower_bound N hN hodd A hfree Dxy Dyz Dxz hhits
  have hqmul : q * (N * cardOn N A) ≤ q * (rsDelCount N Dxy + rsDelCount N Dyz + rsDelCount N Dxz) :=
    Nat.mul_le_mul_left q hdel_lb
  have hle : q * (N * cardOn N A) ≤ p * ((3 * N) * (3 * N)) := Nat.le_trans hqmul hdel_ub
  have hL : q * (N * cardOn N A) = N * (q * cardOn N A) := by
    rw [← Nat.mul_assoc, Nat.mul_comm q N, Nat.mul_assoc]
  have hR : p * ((3 * N) * (3 * N)) = N * (9 * p * N) := by
    rw [h3sq]
    calc p * (9 * N * N)
      _ = (p * 9) * N * N := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]
      _ = (9 * p) * N * N := by rw [Nat.mul_comm p 9]
      _ = N * (9 * p * N) := by rw [Nat.mul_comm (9 * p * N) N]
  rw [hL, hR] at hle
  exact Nat.le_of_mul_le_mul_left hle hN

-- ============================================================================
-- A10: Polynomial Method Base-p Carry Destruction & Freiman Loss Barrier
-- ============================================================================

private theorem mul_pow_eq (a b n : Nat) : (a * b) ^ n = a ^ n * b ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [Nat.pow_succ, ih]
    rw [Nat.mul_assoc, ← Nat.mul_assoc (b ^ k) a b, Nat.mul_comm (b ^ k) a,
        Nat.mul_assoc a (b ^ k) b, ← Nat.mul_assoc]

/-- A10: Universal Base-`p` Carry Destruction & Exact Freiman No-Carry Polynomial Loss Barrier.
    For EVERY base `p >= 3` and EVERY dimension `n`:
    (1) `(p - 1, p, p + 1)` is a genuine integer 3-AP (`(p - 1) + (p + 1) = 2 * p`),
        yet its base-`p` digit-1 projection `(0, 1, 1)` FAILS to be a 3-AP mod `p`:
        `((p - 1)/p + (p + 1)/p) % p = 1 ≠ 2 % p = (2 * (p/p)) % p`;
    (2) Restricting digits to `< (p + 1) / 2` avoids all carries (`a + b < p`),
        yet suffers an EXPONENTIAL polynomial-in-`N` density loss `≤ (2/3)^n`:
        `3^n * ((p + 1) / 2)^n ≤ 2^n * p^n`! -/
theorem a10_polynomial_carry_and_freiman_loss (p n : Nat) (hp : 3 ≤ p) :
    ((p - 1) + (p + 1) = 2 * p) ∧
    (((p - 1) / p + (p + 1) / p) % p ≠ (2 * (p / p)) % p) ∧
    (∀ a b : Nat, a < (p + 1) / 2 → b < (p + 1) / 2 → a + b < p) ∧
    (3 ^ n * ((p + 1) / 2) ^ n ≤ 2 ^ n * p ^ n) := by
  refine ⟨by omega, ?_, ?_, ?_⟩
  · have h0 : (p - 1) / p = 0 := Nat.div_eq_of_lt (by omega)
    have h1 : p / p = 1 := Nat.div_self (by omega)
    have h2 : (p + 1) / p = 1 := by
      have : p + 1 = 1 + p * 1 := by omega
      rw [this, Nat.add_mul_div_left 1 1 (by omega), Nat.div_eq_of_lt (by omega)]
    rw [h0, h1, h2]
    have hm1 : (0 + 1) % p = 1 := Nat.mod_eq_of_lt (by omega)
    have hm2 : (2 * 1) % p = 2 := Nat.mod_eq_of_lt (by omega)
    rw [hm1, hm2]; omega
  · intro a b ha hb; omega
  · have hbase : 3 * ((p + 1) / 2) ≤ 2 * p := by omega
    rw [← mul_pow_eq, ← mul_pow_eq]
    exact nat_pow_le_pow_left hbase n

-- ============================================================================
-- A11: Hypergraph Container Extremal Ceiling & Exponential Counting Amplification
-- ============================================================================

def subSet (N : Nat) (A B : Nat → Bool) : Prop :=
  ∀ x : Nat, x < N → A x = true → B x = true

def subSetB (N : Nat) (A B : Nat → Bool) : Bool :=
  match N with
  | 0 => true
  | n + 1 => subSetB n A B && (!(A n) || B n)

theorem subSetB_eq_true_iff (N : Nat) (A B : Nat → Bool) :
    subSetB N A B = true ↔ subSet N A B := by
  induction N with
  | zero =>
    constructor
    · intro _ x hx; omega
    · intro _; rfl
  | succ n ih =>
    simp only [subSetB, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', ih]
    constructor
    · rintro ⟨hpre, hlast⟩ x hx hAx
      by_cases hxn : x = n
      · subst hxn
        rcases hlast with hfalse | hB
        · rw [hAx] at hfalse; cases hfalse
        · exact hB
      · exact hpre x (by omega) hAx
    · intro hsub
      refine ⟨fun x hx hAx => hsub x (by omega) hAx, ?_⟩
      cases hAn : A n
      · exact Or.inl rfl
      · exact Or.inr (hsub n (by omega) hAn)

theorem cardOn_le_of_subSet (N : Nat) (A B : Nat → Bool) (h : subSet N A B) :
    cardOn N A ≤ cardOn N B := by
  unfold cardOn
  refine sumNat_le (fun x hx => ?_)
  cases hAx : A x
  · simp
  · have hBx := h x hx hAx
    simp [hBx]

def decodeMask (m x : Nat) : Bool := m.testBit x

private theorem testBit_eq_div_mod (m x : Nat) :
    m.testBit x = decide ((m / 2 ^ x) % 2 = 1) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]

private theorem testBit_lt_pow_false (m n : Nat) (hm : m < 2 ^ n) :
    m.testBit n = false := by
  rw [testBit_eq_div_mod, Nat.div_eq_of_lt hm]; rfl

private theorem testBit_add_pow_self (m n : Nat) (hm : m < 2 ^ n) :
    (2 ^ n + m).testBit n = true := by
  rw [testBit_eq_div_mod]
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  have hdiv : (2 ^ n + m) / 2 ^ n = 1 := by
    have : 2 ^ n + m = m + 2 ^ n * 1 := by omega
    rw [this, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hm]
  rw [hdiv]; rfl

private theorem testBit_add_pow_lt (m n x : Nat) (hx : x < n) :
    (2 ^ n + m).testBit x = m.testBit x := by
  rw [testBit_eq_div_mod, testBit_eq_div_mod]
  have hpos : 0 < 2 ^ x := Nat.two_pow_pos x
  have hpow : 2 ^ n = 2 ^ x * (2 * 2 ^ (n - x - 1)) := by
    have heq : n = x + (1 + (n - x - 1)) := by omega
    conv => lhs; rw [heq]
    rw [Nat.pow_add, Nat.pow_add, Nat.pow_one]
  have hdiv : (2 ^ n + m) / 2 ^ x = m / 2 ^ x + 2 * 2 ^ (n - x - 1) := by
    rw [hpow, Nat.add_comm, Nat.add_mul_div_left _ _ hpos]
  rw [hdiv, Nat.add_mul_mod_self_left]

private theorem subSetB_congr_left (n : Nat) (A1 A2 B : Nat → Bool)
    (h : ∀ x, x < n → A1 x = A2 x) :
    subSetB n A1 B = subSetB n A2 B := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [subSetB]
    rw [ih (fun x hx => h x (by omega)), h k (by omega)]

/-- Exact Subset Counting Identity: for ANY `N` and container `c`,
    the number of bitmasks `m < 2^N` contained in `c` is EXACTLY `2^(|c|)`. -/
theorem a11_exact_subset_count (N : Nat) (c : Nat → Bool) :
    sumNat (2 ^ N) (fun m => if subSetB N (decodeMask m) c then 1 else 0) = 2 ^ cardOn N c := by
  induction N with
  | zero => simp [sumNat, subSetB, cardOn]
  | succ n ih =>
    have h2 : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by
      rw [Nat.pow_succ, Nat.mul_two]
    rw [h2, sumNat_add_split]
    have hfirst : sumNat (2 ^ n) (fun m => if subSetB (n + 1) (decodeMask m) c then 1 else 0) =
        2 ^ cardOn n c := by
      rw [sumNat_congr (g := fun m => if subSetB n (decodeMask m) c then 1 else 0) (fun m hm => by
        have hbit : decodeMask m n = false := testBit_lt_pow_false m n hm
        simp [subSetB, hbit])]
      exact ih
    have hcard : cardOn (n + 1) c = cardOn n c + (if c n then 1 else 0) := by
      unfold cardOn; simp [sumNat]
    cases hcn : c n
    · have hsecond : sumNat (2 ^ n) (fun m => if subSetB (n + 1) (decodeMask (2 ^ n + m)) c then 1 else 0) = 0 := by
        rw [sumNat_congr (g := fun _ => 0) (fun m hm => by
          have hbit : decodeMask (2 ^ n + m) n = true := testBit_add_pow_self m n hm
          simp [subSetB, hbit, hcn])]
        rw [sumNat_const]; omega
      rw [hfirst, hsecond, hcard, hcn]; simp
    · have hsecond : sumNat (2 ^ n) (fun m => if subSetB (n + 1) (decodeMask (2 ^ n + m)) c then 1 else 0) =
          2 ^ cardOn n c := by
        rw [sumNat_congr (g := fun m => if subSetB n (decodeMask m) c then 1 else 0) (fun m hm => by
          have hbit : decodeMask (2 ^ n + m) n = true := testBit_add_pow_self m n hm
          have hpre : subSetB n (decodeMask (2 ^ n + m)) c = subSetB n (decodeMask m) c :=
            subSetB_congr_left n _ _ c (fun x hx => testBit_add_pow_lt m n x hx)
          simp [subSetB, hbit, hcn, hpre])]
        exact ih
      rw [hfirst, hsecond, hcard, hcn]; simp [Nat.pow_succ, Nat.mul_two]

/-- Decidable `k`-AP-free predicate on `{0, ..., N-1}`. -/
def isKAPAt (N k : Nat) (A : Nat → Bool) (a d : Nat) : Bool :=
  (0 < d) && (a + (k - 1) * d < N) && (List.range k).all (fun i => A (a + i * d))

def isKFreeB (N k : Nat) (A : Nat → Bool) : Bool :=
  !((List.range N).any (fun a => (List.range N).any (fun d => isKAPAt N k A a d)))

def countKFree (N k : Nat) : Nat :=
  sumNat (2 ^ N) (fun m => if isKFreeB N k (decodeMask m) then 1 else 0)

def containerMaxCard (N : Nat) : List (Nat → Bool) → Nat
  | [] => 0
  | c :: cs => Nat.max (cardOn N c) (containerMaxCard N cs)

def containerCountBound (N : Nat) : List (Nat → Bool) → Nat
  | [] => 0
  | c :: cs => 2 ^ cardOn N c + containerCountBound N cs

def containerCoverSum (N : Nat) (A : Nat → Bool) : List (Nat → Bool) → Nat
  | [] => 0
  | c :: cs => (if subSetB N A c then 1 else 0) + containerCoverSum N A cs

def coversAllKFree (N k : Nat) (C : List (Nat → Bool)) : Prop :=
  ∀ A : Nat → Bool, isKFreeB N k A = true → ∃ c ∈ C, subSet N A c

private theorem cardOn_le_containerMaxCard (N : Nat) (C : List (Nat → Bool)) (c : Nat → Bool)
    (hc : c ∈ C) : cardOn N c ≤ containerMaxCard N C := by
  induction C with
  | nil => cases hc
  | cons hd tl ih =>
    simp only [containerMaxCard]
    rcases List.mem_cons.mp hc with h | hmem
    · rw [h]; exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hmem) (Nat.le_max_right _ _)

private theorem one_le_containerCoverSum (N : Nat) (A : Nat → Bool) (C : List (Nat → Bool))
    (c : Nat → Bool) (hc : c ∈ C) (hsub : subSet N A c) :
    1 ≤ containerCoverSum N A C := by
  induction C with
  | nil => cases hc
  | cons hd tl ih =>
    simp only [containerCoverSum]
    rcases List.mem_cons.mp hc with h | hmem
    · rw [← h]
      have htrue : subSetB N A c = true := (subSetB_eq_true_iff N A c).mpr hsub
      rw [htrue]; simp
    · have htl := ih hmem; omega

private theorem sumNat_containerCoverSum_eq (N : Nat) (C : List (Nat → Bool)) :
    sumNat (2 ^ N) (fun m => containerCoverSum N (decodeMask m) C) = containerCountBound N C := by
  induction C with
  | nil =>
    simp only [containerCoverSum, containerCountBound]
    rw [sumNat_const]; omega
  | cons c cs ih =>
    simp only [containerCoverSum, containerCountBound]
    rw [sumNat_add, a11_exact_subset_count, ih]

/-- A11: Exact Hypergraph Container Extremal Ceiling & Exponential Counting Amplification.
    For EVERY `N`, `k`, and container family `C` covering all `k`-AP-free subsets of `{0,...,N-1}`:
    (1) Extremal ceiling: every `k`-AP-free set `A` has `|A| ≤ max_{c ∈ C} |c|`;
    (2) Counting amplification: `#(k-AP-free subsets of {0,...,N-1}) ≤ ∑_{c ∈ C} 2^(|c|)`. -/
theorem a11_hypergraph_container_duality (N k : Nat) (C : List (Nat → Bool))
    (hcov : coversAllKFree N k C) :
    (∀ A : Nat → Bool, isKFreeB N k A = true → cardOn N A ≤ containerMaxCard N C) ∧
    (countKFree N k ≤ containerCountBound N C) := by
  constructor
  · intro A hA
    rcases hcov A hA with ⟨c, hc, hsub⟩
    exact Nat.le_trans (cardOn_le_of_subSet N A c hsub) (cardOn_le_containerMaxCard N C c hc)
  · unfold countKFree
    rw [← sumNat_containerCoverSum_eq N C]
    refine sumNat_le (fun m _ => ?_)
    cases hf : isKFreeB N k (decodeMask m)
    · simp
    · rcases hcov (decodeMask m) hf with ⟨c, hc, hsub⟩
      simpa using one_le_containerCoverSum N (decodeMask m) C c hc hsub

-- ============================================================================
-- A12: Grand Strategic Master Synthesis (All 11 Angles Unified in One Theorem)
-- ============================================================================

/-- A12: Grand Strategic Master Synthesis for Erdős Problem #142.
    Simultaneously packages the core exact quantitative reductions, lower bounds,
    and structural barriers of all 11 strategic angles `A01`–`A11` into one
    machine-checked, choice-free (`[propext, Quot.sound]`) conjunction! -/
theorem a12_grand_master_synthesis :
    -- (A01) Constant-boost Faulhaber 1/(q+1) wall vs power-law geometric 1/q escape
    (∀ q T : Nat, T ^ (q + 1) ≤ (q + 1) * sumPow q T) ∧
    (∀ q m : Nat, (2 ^ q - 1) * sumGeomPow q m + 1 = (2 ^ m) ^ q) ∧
    -- (A02) Universal Gowers U^2 <= U^3 monotonicity & all-n Bent F_2^{2n} separation
    (∀ N : Nat, 0 < N → ∀ f : Nat → Int,
      0 ≤ gowersU2Z N f ∧ 0 ≤ gowersU3Z N f ∧
      (gowersU2Z N f) * (gowersU2Z N f) ≤ ((N : Int) * (N : Int)) * gowersU3Z N f) ∧
    (∀ n : Nat,
      gowersU2Xor (4 ^ n) (bentFn n) = ((4 ^ n : Nat) : Int) ^ 2 ∧
      gowersU3Xor (4 ^ n) (bentFn n) = ((4 ^ n : Nat) : Int) ^ 4) ∧
    -- (A03) Exact constant-1 4-AP Generalized von Neumann (all N > 1 coprime to 6)
    (∀ N : Nat, 1 < N → Nat.gcd 2 N = 1 → Nat.gcd 3 N = 1 →
      ∀ M : Int, ∀ f0 f1 f2 f3 : Nat → Int,
      (∀ x, x < N → f1 x * f1 x ≤ M * M) →
      (∀ x, x < N → f2 x * f2 x ≤ M * M) →
      (∀ x, x < N → f3 x * f3 x ≤ M * M) →
      (sum4AP N f0 f1 f2 f3) ^ 8 ≤ (N : Int) ^ 12 * M ^ 24 * gowersU3Z N f0) ∧
    -- (A04) Exact dyadic Abel convergence bridge vs harmonic divergence sharpness
    (∀ J C D : Nat, ∀ B : Nat → Nat,
      (∀ j, j < J → B j ≤ C * (D / (j + 1) - D / (j + 2))) → sumNat J B ≤ C * D) ∧
    (∀ m D : Nat, (∀ j, j < 2 ^ m → (2 * (j + 1)) ∣ D) →
      D + m * (D / 2) ≤ sumNat (2 ^ m) (fun j => D / (j + 1))) ∧
    -- (A05) Exact Sphere ∩ Hyperplane parity lock & zero-carry 3-AP-freeness
    (∀ n : Nat, ∀ x : Nat → Nat, sumSq n x % 2 = sumLin n x % 2) ∧
    -- (A06) Exact cyclic hypergraph regularity k*(p-1) & exact cyclic r_3(5) = 2
    (∀ p k v : Nat, 1 < p → v < p →
      sumNat p (fun a => sumNat (p - 1) (fun d0 =>
        sumNat k (fun j => if (a + j * (d0 + 1)) % p = v then 1 else 0))) = k * (p - 1)) ∧
    -- (A07) Universal all-k all-N Lasserre-2 constant-density (k-2)/(k-1) barrier
    (∀ k N : Nat, 3 ≤ k → ∀ c0 : Int, ∀ c : Nat → Int,
      0 ≤ (((k - 1 : Nat) : Int) * ((k - 1 : Nat) : Int)) * (c0 * c0) +
          2 * (((k - 1 : Nat) : Int) * ((k - 2 : Nat) : Int)) * (c0 * sumInt N c) +
          (((k - 2 : Nat) : Int) * ((k - 2 : Nat) : Int)) * (sumInt N c * sumInt N c) +
          ((k - 2 : Nat) : Int) * sumInt N (fun i => c i * c i)) ∧
    -- (A08) Sharpened 3-AP-free off-diagonal energy floor & strict CS domination
    (∀ N : Nat, ∀ A : Nat → Bool, Is3APFree (fun x => x < N ∧ A x = true) →
      (cardOn N A * cardOn N A - cardOn N A) * (cardOn N A * cardOn N A - cardOn N A) ≤
      (sumsetCard N A - cardOn N A) * (addEnergy N A - cardOn N A)) ∧
    -- (A09) Exact Ruzsa–Szemerédi edge/triangle counts for all odd N
    (∀ N : Nat, 0 < N → N % 2 = 1 → ∀ A : Nat → Bool, isCyclic3APFreeB N A →
      rsTotalEdges N A = 3 * N * cardOn N A ∧ rsTriangleCount N A = N * cardOn N A) ∧
    -- (A10) Universal base-p carry destruction & Freiman (2/3)^n loss barrier
    (∀ p n : Nat, 3 ≤ p →
      (((p - 1) / p + (p + 1) / p) % p ≠ (2 * (p / p)) % p) ∧
      (3 ^ n * ((p + 1) / 2) ^ n ≤ 2 ^ n * p ^ n)) ∧
    -- (A11) Exact Hypergraph Container extremal ceiling & exponential counting amplification
    (∀ N k : Nat, ∀ C : List (Nat → Bool), coversAllKFree N k C →
      (∀ A : Nat → Bool, isKFreeB N k A = true → cardOn N A ≤ containerMaxCard N C) ∧
      (countKFree N k ≤ containerCountBound N C)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact a01_constant_boost_faulhaber_wall
  · exact a01_power_law_geometric_escape
  · intro N hN f
    exact ⟨a02_gowers_U2_nonneg N f, a02_gowers_U3_nonneg N f, a02_gowers_U2_le_U3 N hN f⟩
  · exact a02_bent_quadratic_all_n_separation
  · intro N hN hodd hcop3 M f0 f1 f2 f3 hf1 hf2 hf3
    exact a03_generalized_von_neumann_4ap hN hodd hcop3 M f0 f1 f2 f3 hf1 hf2 hf3
  · exact a04_dyadic_abel_convergence_bridge
  · exact a04_harmonic_divergence_sharpness
  · exact a05_parity_lock
  · exact a06_cyclic_kap_vertex_regularity
  · intro k N hk c0 c
    exact (a07_lasserre2_universal_barrier k N hk c0 c).2.2.2.2
  · intro N A hfree
    exact a08_sharpened_3ap_free_energy_floor hfree
  · intro N hN hodd A hfree
    exact ⟨a09_rs_exact_edge_count N hN hodd A, a09_rs_exact_triangle_count N hN hodd A hfree⟩
  · intro p n hp
    have h := a10_polynomial_carry_and_freiman_loss p n hp
    exact ⟨h.2.1, h.2.2.2⟩
  · exact a11_hypergraph_container_duality

end
end Attack12.Part3
