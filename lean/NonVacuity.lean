module

public import Solution

/-!
# NonVacuity — 12 Constructive Non-Vacuity Witnesses for Angles A01–A12

Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, WA, USA

Constructively witnesses that EVERY hypothesis across `Solution.A01`–`Solution.A12`
is genuinely satisfiable on non-trivial concrete instances (eliminating vacuous truth).
-/

namespace NonVacuity

@[expose] public section

open Attack12
open Attack12.Part1
open Attack12.Part2
open Attack12.Part3
open Solution

/-- NV01: Concrete `q = 2, T = 5` Faulhaber wall (`125 ≤ 3 * 55 = 165`) and `q = 2, m = 3` geometric escape (`3 * 21 + 1 = 64`). -/
theorem nv01_a01_witness :
    5 ^ 3 ≤ 3 * sumPow 2 5 ∧ (2 ^ 2 - 1) * sumGeomPow 2 3 + 1 = (2 ^ 3) ^ 2 :=
  ⟨A01.1 2 5, A01.2.1 2 3⟩

/-- NV02: Concrete `n = 2` Bent quadratic separation on `F_2^4` (`U^2 = 16^2 = 256`, `U^3 = 16^4 = 65536`). -/
theorem nv02_a02_bent_witness :
    gowersU2Xor (4 ^ 2) (bentFn 2) = 256 ∧ gowersU3Xor (4 ^ 2) (bentFn 2) = 65536 := by
  have h := A02.2.2 2
  simpa using h

/-- NV03: Concrete `N = 5` (`gcd(2,5) = gcd(3,5) = 1`), constant-1 `f0 = f1 = f2 = f3 = 1`, `M = 1` saturating GVN-4 (`5^16 ≤ 5^12 * 1 * 5^4`). -/
theorem nv03_a03_gvn4_witness :
    (sum4AP 5 (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1)) ^ 8 ≤
    (5 : Int) ^ 12 * (1 : Int) ^ 24 * gowersU3Z 5 (fun _ => 1) := by
  exact A03 5 (by omega) (by decide) (by decide) 1 (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1)
    (fun _ _ => by decide) (fun _ _ => by decide) (fun _ _ => by decide)

/-- NV04: Concrete `m = 3, D = 840 * 2 = 1680` harmonic sharpness (`1680 + 3 * 840 = 4200 ≤ sum`). -/
theorem nv04_a04_abel_harmonic_witness :
    1680 + 3 * (1680 / 2) ≤ sumNat (2 ^ 3) (fun j => 1680 / (j + 1)) := by
  refine A04.2.2 3 1680 (fun j hj => ?_)
  have : j < 8 := hj
  match j with
  | 0 => exact ⟨840, rfl⟩
  | 1 => exact ⟨420, rfl⟩
  | 2 => exact ⟨280, rfl⟩
  | 3 => exact ⟨210, rfl⟩
  | 4 => exact ⟨168, rfl⟩
  | 5 => exact ⟨140, rfl⟩
  | 6 => exact ⟨120, rfl⟩
  | 7 => exact ⟨105, rfl⟩

/-- NV05: Concrete `n = 4, d = 3` sphere-hyperplane vector `(1, 2, 1, 0)` obeying parity lock, projection floor, and linear ceiling. -/
theorem nv05_a05_sphere_hyperplane_witness :
    let x : Nat → Nat := fun i => match i with | 0 => 1 | 1 => 2 | 2 => 1 | _ => 0
    sumSq 4 x % 2 = sumLin 4 x % 2 ∧
    sumLin 4 x * sumLin 4 x ≤ 4 * sumSq 4 x ∧
    sumSq 4 x ≤ 2 * sumLin 4 x := by
  let x : Nat → Nat := fun i => match i with | 0 => 1 | 1 => 2 | 2 => 1 | _ => 0
  refine ⟨A05.1 4 x, A05.2.1 4 x, A05.2.2.1 4 3 x (fun i hi => ?_)⟩
  match i with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide

/-- NV06: Concrete `p = 5, k = 3` regularity `3 * 4 = 12` and exact cyclic `r_3(5) = 2`. -/
theorem nv06_a06_cyclic_witness :
    sumNat 5 (fun a => sumNat 4 (fun d0 =>
      sumNat 3 (fun j => if (a + j * (d0 + 1)) % 5 = 0 then 1 else 0))) = 12 ∧
    isCyclic3APFree5 3 = true ∧ popcount5 3 = 2 :=
  ⟨A06.2.1 5 3 0 (by omega) (by omega), A06.2.2.2.1, A06.2.2.2.2⟩

/-- NV07: Concrete `k = 4, N = 5` Lasserre-2 positive semidefinite quadratic form for `c0 = -3, c = (1, -2, 3, -1, 2)`. -/
theorem nv07_a07_lasserre2_witness :
    let c : Nat → Int := fun i => match i with | 0 => 1 | 1 => -2 | 2 => 3 | 3 => -1 | _ => 2
    0 ≤ (((4 - 1 : Nat) : Int) * ((4 - 1 : Nat) : Int)) * ((-3 : Int) * (-3 : Int)) +
        2 * (((4 - 1 : Nat) : Int) * ((4 - 2 : Nat) : Int)) * ((-3 : Int) * sumInt 5 c) +
        (((4 - 2 : Nat) : Int) * ((4 - 2 : Nat) : Int)) * (sumInt 5 c * sumInt 5 c) +
        ((4 - 2 : Nat) : Int) * sumInt 5 (fun i => c i * c i) :=
  (A07 4 5 (by omega) (-3) _).2.2.2.2

/-- NV08: Concrete 3-AP-free Stanley set `{0, 1, 3, 4}` in `{0, ..., 4}` satisfying sharpened energy floor (`144 ≤ 4 * 48 = 192`). -/
theorem nv08_a08_stanley4_witness :
    let A : Nat → Bool := fun x => x == 0 || x == 1 || x == 3 || x == 4
    (cardOn 5 A * cardOn 5 A - cardOn 5 A) * (cardOn 5 A * cardOn 5 A - cardOn 5 A) ≤
    (sumsetCard 5 A - cardOn 5 A) * (addEnergy 5 A - cardOn 5 A) := by
  let A : Nat → Bool := fun x => x == 0 || x == 1 || x == 3 || x == 4
  refine A08.1 5 A ?_
  intro x y z ⟨hx, hAx⟩ ⟨hy, hAy⟩ ⟨hz, hAz⟩ hap
  have hx' : x = 0 ∨ x = 1 ∨ x = 3 ∨ x = 4 := by
    revert hAx; dsimp only [A]; match x with
    | 0 => intro _; exact Or.inl rfl
    | 1 => intro _; exact Or.inr (Or.inl rfl)
    | 2 => intro h; cases h
    | 3 => intro _; exact Or.inr (Or.inr (Or.inl rfl))
    | 4 => intro _; exact Or.inr (Or.inr (Or.inr rfl))
    | n + 5 => omega
  have hy' : y = 0 ∨ y = 1 ∨ y = 3 ∨ y = 4 := by
    revert hAy; dsimp only [A]; match y with
    | 0 => intro _; exact Or.inl rfl
    | 1 => intro _; exact Or.inr (Or.inl rfl)
    | 2 => intro h; cases h
    | 3 => intro _; exact Or.inr (Or.inr (Or.inl rfl))
    | 4 => intro _; exact Or.inr (Or.inr (Or.inr rfl))
    | n + 5 => omega
  have hz' : z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 := by
    revert hAz; dsimp only [A]; match z with
    | 0 => intro _; exact Or.inl rfl
    | 1 => intro _; exact Or.inr (Or.inl rfl)
    | 2 => intro h; cases h
    | 3 => intro _; exact Or.inr (Or.inr (Or.inl rfl))
    | 4 => intro _; exact Or.inr (Or.inr (Or.inr rfl))
    | n + 5 => omega
  rcases hx' with rfl | rfl | rfl | rfl <;>
  rcases hy' with rfl | rfl | rfl | rfl <;>
  rcases hz' with rfl | rfl | rfl | rfl <;> omega

/-- NV09: Concrete odd `N = 5`, cyclic 3-AP-free `A = {0, 1}` giving `|E| = 30`, `#Tri = 10`. -/
theorem nv09_a09_rs_witness :
    let A : Nat → Bool := fun x => x == 0 || x == 1
    rsTotalEdges 5 A = 30 ∧ rsTriangleCount 5 A = 10 := by
  let A : Nat → Bool := fun x => x == 0 || x == 1
  have hfree : isCyclic3APFreeB 5 A := by
    intro x y z hx hy hz hAx hAy hAz hap
    have hx' : x = 0 ∨ x = 1 := by
      revert hAx; dsimp only [A]; match x with
      | 0 => intro _; exact Or.inl rfl
      | 1 => intro _; exact Or.inr rfl
      | 2 => intro h; cases h
      | 3 => intro h; cases h
      | 4 => intro h; cases h
      | n + 5 => omega
    have hy' : y = 0 ∨ y = 1 := by
      revert hAy; dsimp only [A]; match y with
      | 0 => intro _; exact Or.inl rfl
      | 1 => intro _; exact Or.inr rfl
      | 2 => intro h; cases h
      | 3 => intro h; cases h
      | 4 => intro h; cases h
      | n + 5 => omega
    have hz' : z = 0 ∨ z = 1 := by
      revert hAz; dsimp only [A]; match z with
      | 0 => intro _; exact Or.inl rfl
      | 1 => intro _; exact Or.inr rfl
      | 2 => intro h; cases h
      | 3 => intro h; cases h
      | 4 => intro h; cases h
      | n + 5 => omega
    rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;> rcases hz' with rfl | rfl <;> first | exact ⟨rfl, rfl⟩ | (exfalso; revert hap; decide)
  have hE := a09_rs_exact_edge_count 5 (by omega) (by decide) A
  have hT := a09_rs_exact_triangle_count 5 (by omega) (by decide) A hfree
  have hc : cardOn 5 A = 2 := rfl
  rw [hc] at hE hT
  exact ⟨hE, hT⟩

/-- NV10: Concrete `p = 3, n = 4` base-3 carry destruction on `(2, 3, 4)` and exact `(2/3)^4` Freiman density loss (`1296 ≤ 1296`). -/
theorem nv10_a10_carry_witness :
    ((2 / 3 + 4 / 3) % 3 ≠ (2 * (3 / 3)) % 3) ∧ (3 ^ 4 * ((3 + 1) / 2) ^ 4 ≤ 2 ^ 4 * 3 ^ 4) :=
  ⟨(A10 3 4 (by omega)).2.1, (A10 3 4 (by omega)).2.2.2⟩

/-- NV11: Concrete `N = 3, k = 3` exact maximal container family `[{0,1}, {0,2}, {1,2}]` (`maxCard = 2`, `countKFree 3 3 = 7 ≤ 12`). -/
theorem nv11_a11_container_witness :
    let c0 : Nat → Bool := fun x => x == 0 || x == 1
    let c1 : Nat → Bool := fun x => x == 0 || x == 2
    let c2 : Nat → Bool := fun x => x == 1 || x == 2
    let C := [c0, c1, c2]
    containerMaxCard 3 C = 2 ∧ countKFree 3 3 ≤ containerCountBound 3 C := by
  let c0 : Nat → Bool := fun x => x == 0 || x == 1
  let c1 : Nat → Bool := fun x => x == 0 || x == 2
  let c2 : Nat → Bool := fun x => x == 1 || x == 2
  let C := [c0, c1, c2]
  have hcov : coversAllKFree 3 3 C := by
    intro A hfree
    cases h2 : A 2
    · refine ⟨c0, List.mem_cons_self, fun x hx hAx => ?_⟩
      match x with
      | 0 => rfl
      | 1 => rfl
      | 2 => rw [h2] at hAx; cases hAx
    · cases h1 : A 1
      · refine ⟨c1, List.mem_cons_of_mem _ List.mem_cons_self, fun x hx hAx => ?_⟩
        match x with
        | 0 => rfl
        | 1 => rw [h1] at hAx; cases hAx
        | 2 => rfl
      · cases h0 : A 0
        · refine ⟨c2, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), fun x hx hAx => ?_⟩
          match x with
          | 0 => rw [h0] at hAx; cases hAx
          | 1 => rfl
          | 2 => rfl
        · exfalso
          have hbad : isKFreeB 3 3 A = false := by
            have hr : List.range 3 = [0, 1, 2] := rfl
            unfold isKFreeB isKAPAt
            rw [hr]
            simp [h0, h1, h2]
          rw [hbad] at hfree; cases hfree
  exact ⟨rfl, (A11 3 3 C hcov).2⟩

/-- NV12: Master bundle witness confirming `A12` instantiates non-vacuously. -/
theorem nv12_master_witness :
    (5 ^ 3 ≤ 3 * sumPow 2 5) ∧ (gowersU3Xor (4 ^ 2) (bentFn 2) = 65536) ∧
    (3 ^ 4 * ((3 + 1) / 2) ^ 4 ≤ 2 ^ 4 * 3 ^ 4) :=
  ⟨A12.1.1 2 5, (A12.2.1.2.2 2).2, (A12.2.2.2.2.2.2.2.2.2.1 3 4 (by omega)).2.2.2⟩

end
end NonVacuity
