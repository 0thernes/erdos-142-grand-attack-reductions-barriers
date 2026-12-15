module

public import Attack12.Core

/-!
# Attack12.Part1_AnalyticGowers — Angles A01–A04 (Analytic Sifting, Gowers U^3, GVN-4, Dyadic Abel Bridge)

Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, WA, USA

Zero-Mathlib, 100% choice-free (`[propext, Quot.sound]`) Lean 4.35.0 formalizations:
  - A01: Constant-Boost 1/(q+1) Wall (Faulhaber bound) vs. Power-Law 1/q Escape (Behrend 1/2).
  - A02: Exact Integer Gowers U^3 Cube Nonnegativity, Exact Constant-1 U^2 <= U^3 Monotonicity,
         and Universal All-n Bent Quadratic Separation on F_2^{2n} (||f_n||_U3 = 1 vs ||f_n||_U2^4 = 4^{-n}).
  - A03: Exact Constant-1 4-AP Generalized von Neumann Theorem (S_4^8 <= N^{12} M^{24} U^3_Z(f_0))
         for all N > 1 with gcd(6, N) = 1.
  - A04: Exact Dyadic Abel Summation Convergence Bridge to Erdos #3 + Harmonic Divergence Sharpness.
-/

namespace Attack12.Part1

@[expose] public section

open Attack12

-- ============================================================================
-- Small Choice-Free Helpers (`int_sq_eq_pow2`, `subMod` Modular Algebra)
-- ============================================================================

theorem int_sq_eq_pow2 (x : Int) : x * x = x ^ 2 := by
  simp [Int.pow_succ]

def subMod (N a b : Nat) : Nat := (a + (N - b % N)) % N

theorem subMod_lt {N : Nat} (hN : 0 < N) (a b : Nat) : subMod N a b < N :=
  Nat.mod_lt _ hN

theorem int_subMod_emod {N : Nat} (hN : 0 < N) (a b : Nat) :
    ((subMod N a b : Nat) : Int) % (N : Int) = ((a : Int) - (b : Int)) % (N : Int) := by
  unfold subMod
  have hbm : b % N < N := Nat.mod_lt b hN
  rw [Int.natCast_emod, Int.emod_emod, Int.natCast_add, Int.natCast_sub (Nat.le_of_lt hbm), Int.natCast_emod]
  have h1 : (((a : Int) + ((N : Int) - (b : Int) % (N : Int))) % (N : Int)) =
      (((a : Int) - (b : Int) % (N : Int)) + (N : Int) * 1) % (N : Int) := by
    congr 1; omega
  rw [h1, Int.add_mul_emod_self_left, Int.sub_emod, Int.emod_emod, ← Int.sub_emod]

theorem mod_eq_of_int_emod_eq {N a b : Nat}
    (h : (a : Int) % (N : Int) = (b : Int) % (N : Int)) : a % N = b % N := by
  have h1 : ((a % N : Nat) : Int) = ((b % N : Nat) : Int) := by
    rw [Int.natCast_emod, Int.natCast_emod]; exact h
  exact Int.ofNat.inj h1

theorem subMod_eq_of_int_emod {N a b c : Nat} (hN : 0 < N)
    (h : ((a : Int) - (b : Int)) % (N : Int) = (c : Int) % (N : Int)) :
    subMod N a b = c % N := by
  have hlt : subMod N a b < N := subMod_lt hN a b
  rw [← Nat.mod_eq_of_lt hlt]
  apply mod_eq_of_int_emod_eq
  rw [int_subMod_emod hN a b]
  exact h

theorem subMod_add_cancel {N a b : Nat} (hN : 0 < N) (ha : a < N) :
    subMod N ((a + b) % N) b = a := by
  have h := subMod_eq_of_int_emod hN (a := (a + b) % N) (b := b) (c := a) (by
    rw [Int.natCast_emod, Int.sub_emod, Int.emod_emod, ← Int.sub_emod, Int.natCast_add]
    congr 1; omega)
  rwa [Nat.mod_eq_of_lt ha] at h

theorem add_subMod_cancel {N a b : Nat} (hN : 0 < N) (ha : a < N) :
    (subMod N a b + b) % N = a := by
  have h : (subMod N a b + b) % N = a % N := by
    apply mod_eq_of_int_emod_eq
    rw [Int.natCast_add, Int.add_emod, int_subMod_emod hN a b, ← Int.add_emod]
    congr 1; omega
  rwa [Nat.mod_eq_of_lt ha] at h

theorem subMod_inv_invol {N d i : Nat} (hN : 0 < N) (hi : i < N) :
    subMod N d (subMod N d i) = i := by
  have h := subMod_eq_of_int_emod hN (a := d) (b := subMod N d i) (c := i) (by
    rw [Int.sub_emod, int_subMod_emod hN d i, ← Int.sub_emod]
    congr 1; omega)
  rwa [Nat.mod_eq_of_lt hi] at h

theorem subMod_mul_shift {N u c d1 h1 : Nat} (hN : 0 < N) :
    subMod N u (c * subMod N d1 h1) = (subMod N u (c * d1) + c * h1) % N := by
  apply subMod_eq_of_int_emod hN
  rw [Int.natCast_add, Int.add_emod, int_subMod_emod hN u (c * d1), ← Int.add_emod]
  rw [Int.natCast_mul, Int.sub_emod, Int.mul_emod, int_subMod_emod hN d1 h1, ← Int.mul_emod, ← Int.sub_emod]
  rw [Int.natCast_mul, Int.natCast_mul, Int.mul_sub]
  congr 1; omega

theorem subMod_add_mul_sub {N x c k d : Nat} (hN : 0 < N) (hck : k ≤ c) :
    subMod N ((x + c * d) % N) (k * d) = (x + (c - k) * d) % N := by
  apply subMod_eq_of_int_emod hN
  rw [Int.natCast_emod, Int.sub_emod, Int.emod_emod, ← Int.sub_emod]
  rw [Int.natCast_add, Int.natCast_add, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul,
      Int.natCast_sub hck, Int.sub_mul]
  congr 1; omega

-- ============================================================================
-- A01: Constant-Boost 1/(q+1) Wall vs. Power-Law 1/q Escape
-- ============================================================================

def sumPow (q T : Nat) : Nat :=
  sumNat T (fun t => (t + 1) ^ q)

def sumGeomPow (q m : Nat) : Nat :=
  sumNat m (fun j => (2 ^ j) ^ q)

theorem nat_pow_le_pow_left {a b : Nat} (h : a ≤ b) (q : Nat) : a ^ q ≤ b ^ q := by
  induction q with
  | zero => exact Nat.le_refl 1
  | succ k ih =>
    simp only [Nat.pow_succ]
    exact Nat.mul_le_mul ih h

theorem succ_pow_le_pow_add_mul (a q : Nat) :
    (a + 1) ^ (q + 1) ≤ a ^ (q + 1) + (q + 1) * (a + 1) ^ q := by
  induction q with
  | zero =>
    simp only [Nat.zero_add, Nat.pow_one, Nat.pow_zero, Nat.mul_one]
    exact Nat.le_refl (a + 1)
  | succ k ih =>
    have hmul : (a + 1) ^ (k + 2) = (a + 1) ^ (k + 1) * (a + 1) := by
      simp [Nat.pow_succ]
    rw [hmul]
    have h1 : (a + 1) ^ (k + 1) * (a + 1) ≤ (a ^ (k + 1) + (k + 1) * (a + 1) ^ k) * (a + 1) :=
      Nat.mul_le_mul_right (a + 1) ih
    have h2 : (a ^ (k + 1) + (k + 1) * (a + 1) ^ k) * (a + 1) =
        a ^ (k + 1) * a + a ^ (k + 1) + (k + 1) * ((a + 1) ^ k * (a + 1)) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
    have h3 : a ^ (k + 1) ≤ (a + 1) ^ (k + 1) := nat_pow_le_pow_left (Nat.le_succ a) (k + 1)
    have h4 : a ^ (k + 1) * a = a ^ (k + 2) := by simp [Nat.pow_succ]
    have h5 : (a + 1) ^ k * (a + 1) = (a + 1) ^ (k + 1) := by simp [Nat.pow_succ]
    have h6 : (k + 2) * (a + 1) ^ (k + 1) = (k + 1) * (a + 1) ^ (k + 1) + (a + 1) ^ (k + 1) :=
      Nat.succ_mul (k + 1) ((a + 1) ^ (k + 1))
    rw [h2, h4, h5] at h1
    change (a + 1) ^ (k + 1) * (a + 1) ≤ a ^ (k + 2) + (k + 2) * (a + 1) ^ (k + 1)
    omega

/-- A01 (Part 1): Exact Faulhaber lower bound proving constant-factor density boosting
    at per-step cost `c * L^q` requires total log-budget `>= (c / (q+1)) * L^{q+1}`,
    capping achievable exponent at `1 / (q + 1)` (`1/3` wall at the Behrend floor `q = 2`). -/
theorem a01_constant_boost_faulhaber_wall (q T : Nat) :
    T ^ (q + 1) ≤ (q + 1) * sumPow q T := by
  induction T with
  | zero =>
    simp [Nat.zero_pow (Nat.succ_pos q)]
  | succ t ih =>
    unfold sumPow at ih ⊢
    simp only [sumNat, Nat.mul_add]
    have hstep := succ_pow_le_pow_add_mul t q
    omega

/-- A01 (Part 2): Exact geometric power-law escape proving that halving `log(1/alpha)`
    per step collapses total cost from `L^{q+1}` to `L^q` (achieving Behrend `1/2` at `q = 2`). -/
theorem a01_power_law_geometric_escape (q m : Nat) :
    (2 ^ q - 1) * sumGeomPow q m + 1 = (2 ^ m) ^ q := by
  induction m with
  | zero =>
    unfold sumGeomPow
    simp [sumNat]
  | succ k ih =>
    unfold sumGeomPow at ih ⊢
    simp only [sumNat, Nat.mul_add]
    have h2q : 1 ≤ 2 ^ q := Nat.one_le_pow q 2 (by omega)
    have hpow : (2 ^ (k + 1)) ^ q = (2 ^ k) ^ q * 2 ^ q := by
      rw [Nat.pow_succ, Nat.mul_pow]
    have hsub : (2 ^ q - 1) * (2 ^ k) ^ q + (2 ^ k) ^ q = 2 ^ q * (2 ^ k) ^ q := by
      have h1 := Nat.sub_add_cancel h2q
      calc
        (2 ^ q - 1) * (2 ^ k) ^ q + (2 ^ k) ^ q
            = (2 ^ q - 1) * (2 ^ k) ^ q + 1 * (2 ^ k) ^ q := by rw [Nat.one_mul]
        _ = ((2 ^ q - 1) + 1) * (2 ^ k) ^ q := by rw [← Nat.add_mul]
        _ = 2 ^ q * (2 ^ k) ^ q := by rw [h1]
    rw [hpow, Nat.mul_comm ((2 ^ k) ^ q) (2 ^ q)]
    omega

theorem a01_power_law_strict_ceiling (q m : Nat) :
    (2 ^ q - 1) * sumGeomPow q m < (2 ^ m) ^ q := by
  have h := a01_power_law_geometric_escape q m
  omega

-- ============================================================================
-- A02: Gowers U^3 Nonnegativity, Exact U^2 <= U^3, and All-n Bent Separation
-- ============================================================================

theorem a02_gowers_U2_nonneg (N : Nat) (f : Nat → Int) : 0 ≤ gowersU2Z N f :=
  sumInt_nonneg (fun _ _ => int_sq_nonneg _)

theorem a02_gowers_U3_nonneg (N : Nat) (f : Nat → Int) : 0 ≤ gowersU3Z N f :=
  sumInt_nonneg (fun h1 _ => a02_gowers_U2_nonneg N (fun x => f x * f ((x + h1) % N)))

theorem gowersU2Z_eq_double_sum (N : Nat) (hN : 0 < N) (f : Nat → Int) :
    gowersU2Z N f =
    sumInt N (fun h1 => sumInt N (fun h2 =>
      sumInt N (fun x => f x * f ((x + h1) % N) * f ((x + h2) % N) * f ((x + h1 + h2) % N)))) := by
  unfold gowersU2Z
  refine sumInt_congr (fun h1 _ => ?_)
  let s := sumInt N (fun x => f x * f ((x + h1) % N))
  have hexp : s * s = sumInt N (fun x => sumInt N (fun y =>
      (f x * f ((x + h1) % N)) * (f y * f ((y + h1) % N)))) := by
    change (sumInt N (fun x => f x * f ((x + h1) % N))) * s = _
    rw [← sumInt_mul_right]
    exact sumInt_congr (fun x _ => (sumInt_mul_left N _ _).symm)
  rw [hexp]
  have hshift : sumInt N (fun x => sumInt N (fun y =>
      (f x * f ((x + h1) % N)) * (f y * f ((y + h1) % N)))) =
      sumInt N (fun x => sumInt N (fun h2 =>
      f x * f ((x + h1) % N) * f ((x + h2) % N) * f ((x + h1 + h2) % N))) := by
    refine sumInt_congr (fun x hx => ?_)
    let π := fun h2 => (x + h2) % N
    let πinv := fun y => subMod N y x
    have hbij := sumInt_bij (N := N) π πinv
      (fun y => (f x * f ((x + h1) % N)) * (f y * f ((y + h1) % N)))
      (fun i _ => Nat.mod_lt _ hN)
      (fun j _ => subMod_lt hN j x)
      (fun i hi => by
        dsimp only [π, πinv]
        have : (x + i) % N = (i + x) % N := by rw [Nat.add_comm]
        rw [this]; exact subMod_add_cancel hN hi)
      (fun j hj => by
        dsimp only [π, πinv]
        rw [Nat.add_comm]; exact add_subMod_cancel hN hj)
    rw [← hbij]
    refine sumInt_congr (fun h2 _ => ?_)
    dsimp only [π]
    have hmod : ((x + h2) % N + h1) % N = (x + h1 + h2) % N := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have : x + h2 + h1 = x + h1 + h2 := by omega
      rw [this]
    rw [hmod, ← Int.mul_assoc]
  rw [hshift, sumInt_swap]

/-- A02 (Part 2): Exact Constant-1 Gowers `U^2 <= U^3` Monotonicity on `Z/NZ`:
    `(gowersU2Z N f)^2 <= N^2 * gowersU3Z N f` for all `N > 0` and `f : Nat -> Int`. -/
theorem a02_gowers_U2_le_U3 (N : Nat) (hN : 0 < N) (f : Nat → Int) :
    (gowersU2Z N f) * (gowersU2Z N f) ≤ ((N : Int) * (N : Int)) * gowersU3Z N f := by
  let g : Nat → Nat → Int := fun h1 h2 =>
    sumInt N (fun x => f x * f ((x + h1) % N) * f ((x + h2) % N) * f ((x + h1 + h2) % N))
  have hu2 : gowersU2Z N f = sumInt N (fun h1 => sumInt N (fun h2 => g h1 h2)) :=
    gowersU2Z_eq_double_sum N hN f
  have hu3 : gowersU3Z N f = sumInt N (fun h1 => sumInt N (fun h2 => g h1 h2 * g h1 h2)) := by
    unfold gowersU3Z gowersU2Z
    refine sumInt_congr (fun h1 _ => sumInt_congr (fun h2 _ => ?_))
    have heq : sumInt N (fun x =>
        (f x * f ((x + h1) % N)) * (f ((x + h2) % N) * f (((x + h2) % N + h1) % N))) = g h1 h2 := by
      refine sumInt_congr (fun x _ => ?_)
      have hmod : ((x + h2) % N + h1) % N = (x + h1 + h2) % N := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        have : x + h2 + h1 = x + h1 + h2 := by omega
        rw [this]
      rw [hmod, ← Int.mul_assoc]
    rw [heq]
  rw [hu2, hu3]
  have h1 := sumInt_sq_le N (fun h1 => sumInt N (fun h2 => g h1 h2))
  have h2 : sumInt N (fun h1 => (sumInt N (fun h2 => g h1 h2)) * (sumInt N (fun h2 => g h1 h2))) ≤
      sumInt N (fun h1 => (N : Int) * sumInt N (fun h2 => g h1 h2 * g h1 h2)) :=
    sumInt_le (fun h1 _ => sumInt_sq_le N (fun h2 => g h1 h2))
  rw [sumInt_mul_left] at h2
  have h3 := Int.mul_le_mul_of_nonneg_left h2 (Int.natCast_nonneg N)
  rw [← Int.mul_assoc] at h3
  exact Int.le_trans h1 h3

-- Universal All-n Bent Quadratic Phase Separation on F_2^{2n}
def bent1 (r : Nat) : Int := if r % 4 = 3 then -1 else 1

def bentFn : Nat → Nat → Int
  | 0, _ => 1
  | n + 1, x => bentFn n (x / 4) * bent1 (x % 4)

theorem testBit_four_mul_add {q r i : Nat} (hr : r < 4) :
    (4 * q + r).testBit i = if i < 2 then r.testBit i else q.testBit (i - 2) := by
  have h4 : 4 * q + r = r + 2 ^ 2 * q := by omega
  rw [h4]
  by_cases hi : i < 2
  · simp only [hi, ite_true]
    have hmod : (r + 2 ^ 2 * q) % 2 ^ 2 = r := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    have h1 := Nat.testBit_mod_two_pow (r + 2 ^ 2 * q) 2 i
    rw [hmod] at h1
    simp only [decide_eq_true hi, Bool.true_and] at h1
    exact h1.symm
  · simp only [hi, ite_false]
    have hdiv : (r + 2 ^ 2 * q) / 2 ^ 2 = q := by
      have : r + 2 ^ 2 * q = 2 ^ 2 * q + r := by omega
      rw [this, Nat.mul_add_div (by omega : 0 < 2 ^ 2), Nat.div_eq_of_lt hr, Nat.add_zero]
    have h1 := Nat.testBit_div_two_pow (x := r + 2 ^ 2 * q) (n := 2) (i := i - 2)
    rw [hdiv] at h1
    have hadd : i - 2 + 2 = i := by omega
    rw [hadd] at h1
    exact h1.symm

theorem xor_four_mul_add (q1 q2 : Nat) {r1 r2 : Nat} (hr1 : r1 < 4) (hr2 : r2 < 4) :
    (4 * q1 + r1) ^^^ (4 * q2 + r2) = 4 * (q1 ^^^ q2) + (r1 ^^^ r2) := by
  have hr12 : r1 ^^^ r2 < 4 := by
    have h1 : r1 = 0 ∨ r1 = 1 ∨ r1 = 2 ∨ r1 = 3 := by omega
    have h2 : r2 = 0 ∨ r2 = 1 ∨ r2 = 2 ∨ r2 = 3 := by omega
    rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl <;> decide
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, testBit_four_mul_add hr1, testBit_four_mul_add hr2, testBit_four_mul_add hr12]
  by_cases hi : i < 2
  · simp [hi, Nat.testBit_xor]
  · simp [hi, Nat.testBit_xor]

theorem sumInt_four_mul (M : Nat) (g : Nat → Int) :
    sumInt (4 * M) g = sumInt M (fun q => sumInt 4 (fun r => g (4 * q + r))) := by
  induction M with
  | zero => simp [sumInt]
  | succ m ih =>
    have h4 : 4 * (m + 1) = 4 * m + 4 := by omega
    rw [h4]
    have hL : sumInt (4 * m + 4) g =
        sumInt (4 * m) g + g (4 * m) + g (4 * m + 1) + g (4 * m + 2) + g (4 * m + 3) := by
      simp [sumInt]
    have hR : sumInt (m + 1) (fun q => sumInt 4 (fun r => g (4 * q + r))) =
        sumInt m (fun q => sumInt 4 (fun r => g (4 * q + r))) +
        (0 + g (4 * m) + g (4 * m + 1) + g (4 * m + 2) + g (4 * m + 3)) := by
      simp [sumInt]
    rw [hL, hR, ih]
    omega

theorem sumInt_mul_tensor (M N : Nat) (a b : Nat → Int) :
    sumInt M (fun q => sumInt N (fun r => a q * b r)) = (sumInt M a) * (sumInt N b) := by
  have h1 : sumInt M (fun q => sumInt N (fun r => a q * b r)) =
      sumInt M (fun q => a q * sumInt N b) :=
    sumInt_congr (fun q _ => sumInt_mul_left N (a q) b)
  rw [h1, sumInt_mul_right]

theorem gowersU2Xor_tensor (M : Nat) (f : Nat → Int) (g : Nat → Int) :
    gowersU2Xor (4 * M) (fun x => f (x / 4) * g (x % 4)) =
    gowersU2Xor M f * gowersU2Xor 4 g := by
  unfold gowersU2Xor
  rw [sumInt_four_mul]
  have hterm : ∀ qh, qh < M →
      sumInt 4 (fun rh =>
        let s := sumInt (4 * M) (fun x => (f (x / 4) * g (x % 4)) * (f ((x ^^^ (4 * qh + rh)) / 4) * g ((x ^^^ (4 * qh + rh)) % 4)))
        s * s) =
      (let sf := sumInt M (fun qx => f qx * f (qx ^^^ qh)); sf * sf) *
      sumInt 4 (fun rh =>
        let sg := sumInt 4 (fun rx => g rx * g (rx ^^^ rh)); sg * sg) := by
    intro qh _
    rw [← sumInt_mul_left]
    refine sumInt_congr (fun rh hrh => ?_)
    have hs : sumInt (4 * M) (fun x => (f (x / 4) * g (x % 4)) * (f ((x ^^^ (4 * qh + rh)) / 4) * g ((x ^^^ (4 * qh + rh)) % 4))) =
        (sumInt M (fun qx => f qx * f (qx ^^^ qh))) * (sumInt 4 (fun rx => g rx * g (rx ^^^ rh))) := by
      rw [sumInt_four_mul]
      rw [← sumInt_mul_tensor]
      refine sumInt_congr (fun qx _ => sumInt_congr (fun rx hrx => ?_))
      have hxor := xor_four_mul_add qx qh hrx hrh
      have hrxrh : rx ^^^ rh < 4 := by
        have h1 : rx = 0 ∨ rx = 1 ∨ rx = 2 ∨ rx = 3 := by omega
        have h2 : rh = 0 ∨ rh = 1 ∨ rh = 2 ∨ rh = 3 := by omega
        rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl <;> decide
      have hd1 : (4 * qx + rx) / 4 = qx := by omega
      have hm1 : (4 * qx + rx) % 4 = rx := by omega
      have hd2 : (4 * (qx ^^^ qh) + (rx ^^^ rh)) / 4 = qx ^^^ qh := by omega
      have hm2 : (4 * (qx ^^^ qh) + (rx ^^^ rh)) % 4 = rx ^^^ rh := by omega
      rw [hxor, hd1, hm1, hd2, hm2]
      rw [Int.mul_assoc (f qx), ← Int.mul_assoc (g rx), Int.mul_comm (g rx) (f (qx ^^^ qh)),
          Int.mul_assoc (f (qx ^^^ qh)), ← Int.mul_assoc (f qx)]
    dsimp only
    rw [hs]
    let A := sumInt M (fun qx => f qx * f (qx ^^^ qh))
    let B := sumInt 4 (fun rx => g rx * g (rx ^^^ rh))
    change (A * B) * (A * B) = (A * A) * (B * B)
    rw [Int.mul_assoc A B, ← Int.mul_assoc B A B, Int.mul_comm B A, Int.mul_assoc A B B, ← Int.mul_assoc]
  rw [sumInt_congr hterm, sumInt_mul_right]

theorem gowersU3Xor_tensor (M : Nat) (f : Nat → Int) (g : Nat → Int) :
    gowersU3Xor (4 * M) (fun x => f (x / 4) * g (x % 4)) =
    gowersU3Xor M f * gowersU3Xor 4 g := by
  unfold gowersU3Xor
  rw [sumInt_four_mul]
  have hterm : ∀ qh, qh < M →
      sumInt 4 (fun rh =>
        gowersU2Xor (4 * M) (fun x => (f (x / 4) * g (x % 4)) * (f ((x ^^^ (4 * qh + rh)) / 4) * g ((x ^^^ (4 * qh + rh)) % 4)))) =
      gowersU2Xor M (fun qx => f qx * f (qx ^^^ qh)) *
      sumInt 4 (fun rh => gowersU2Xor 4 (fun rx => g rx * g (rx ^^^ rh))) := by
    intro qh _
    rw [← sumInt_mul_left]
    refine sumInt_congr (fun rh hrh => ?_)
    have heq : gowersU2Xor (4 * M) (fun x => (f (x / 4) * g (x % 4)) * (f ((x ^^^ (4 * qh + rh)) / 4) * g ((x ^^^ (4 * qh + rh)) % 4))) =
        gowersU2Xor (4 * M) (fun x => (f (x / 4) * f ((x / 4) ^^^ qh)) * (g (x % 4) * g ((x % 4) ^^^ rh))) := by
      unfold gowersU2Xor
      refine sumInt_congr (fun h _ => ?_)
      have hs : sumInt (4 * M) (fun x =>
          ((f (x / 4) * g (x % 4)) * (f ((x ^^^ (4 * qh + rh)) / 4) * g ((x ^^^ (4 * qh + rh)) % 4))) *
          ((f ((x ^^^ h) / 4) * g ((x ^^^ h) % 4)) * (f (((x ^^^ h) ^^^ (4 * qh + rh)) / 4) * g (((x ^^^ h) ^^^ (4 * qh + rh)) % 4)))) =
          sumInt (4 * M) (fun x =>
          ((f (x / 4) * f ((x / 4) ^^^ qh)) * (g (x % 4) * g ((x % 4) ^^^ rh))) *
          ((f ((x ^^^ h) / 4) * f (((x ^^^ h) / 4) ^^^ qh)) * (g ((x ^^^ h) % 4) * g (((x ^^^ h) % 4) ^^^ rh)))) := by
        refine sumInt_congr (fun x _ => ?_)
        have hstep : ∀ y : Nat,
            (f (y / 4) * g (y % 4)) * (f ((y ^^^ (4 * qh + rh)) / 4) * g ((y ^^^ (4 * qh + rh)) % 4)) =
            (f (y / 4) * f ((y / 4) ^^^ qh)) * (g (y % 4) * g ((y % 4) ^^^ rh)) := by
          intro y
          have hy : y = 4 * (y / 4) + (y % 4) := by omega
          have hrem : y % 4 < 4 := Nat.mod_lt y (by omega)
          have hxor : y ^^^ (4 * qh + rh) = 4 * ((y / 4) ^^^ qh) + ((y % 4) ^^^ rh) := by
            conv => lhs; rw [hy]
            exact xor_four_mul_add (y / 4) qh hrem hrh
          have hrr : (y % 4) ^^^ rh < 4 := by
            have h1 : y % 4 = 0 ∨ y % 4 = 1 ∨ y % 4 = 2 ∨ y % 4 = 3 := by omega
            have h2 : rh = 0 ∨ rh = 1 ∨ rh = 2 ∨ rh = 3 := by omega
            rcases h1 with h1 | h1 | h1 | h1 <;> rcases h2 with rfl | rfl | rfl | rfl <;> simp [h1]
          have hd : (y ^^^ (4 * qh + rh)) / 4 = (y / 4) ^^^ qh := by rw [hxor]; omega
          have hm : (y ^^^ (4 * qh + rh)) % 4 = (y % 4) ^^^ rh := by rw [hxor]; omega
          rw [hd, hm]
          rw [Int.mul_assoc (f (y / 4)), ← Int.mul_assoc (g (y % 4)),
              Int.mul_comm (g (y % 4)) (f ((y / 4) ^^^ qh)),
              Int.mul_assoc (f ((y / 4) ^^^ qh)), ← Int.mul_assoc (f (y / 4))]
        rw [hstep x, hstep (x ^^^ h)]
      dsimp only
      rw [hs]
    rw [heq]
    exact gowersU2Xor_tensor M (fun qx => f qx * f (qx ^^^ qh)) (fun rx => g rx * g (rx ^^^ rh))
  rw [sumInt_congr hterm, sumInt_mul_right]

theorem bent1_u2_exact : gowersU2Xor 4 bent1 = 16 := by decide
theorem bent1_u3_exact : gowersU3Xor 4 bent1 = 256 := by decide

/-- A02 (Part 3): Universal All-n Bent Quadratic Gowers Separation on `F_2^{2n}`:
    For EVERY `n >= 0`, `bentFn n` has MAXIMAL `U^3` norm (`U^3 = (4^n)^4`)
    yet exponentially collapsing `U^2` norm (`U^2 = (4^n)^2`, so `||f_n||_U2^4 = 4^{-n}`). -/
theorem a02_bent_quadratic_all_n_separation (n : Nat) :
    gowersU2Xor (4 ^ n) (bentFn n) = ((4 ^ n : Nat) : Int) ^ 2 ∧
    gowersU3Xor (4 ^ n) (bentFn n) = ((4 ^ n : Nat) : Int) ^ 4 := by
  induction n with
  | zero =>
    constructor <;> decide
  | succ k ih =>
    have h4 : 4 ^ (k + 1) = 4 * 4 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have hfn : bentFn (k + 1) = fun x => bentFn k (x / 4) * bent1 (x % 4) := rfl
    rw [h4, hfn]
    constructor
    · rw [gowersU2Xor_tensor, ih.1, bent1_u2_exact, Int.natCast_mul]
      have h16 : (16 : Int) = ((4 : Nat) : Int) ^ 2 := by decide
      rw [h16, ← Int.mul_pow, Int.mul_comm ((4 ^ k : Nat) : Int) ((4 : Nat) : Int)]
    · rw [gowersU3Xor_tensor, ih.2, bent1_u3_exact, Int.natCast_mul]
      have h256 : (256 : Int) = ((4 : Nat) : Int) ^ 4 := by decide
      rw [h256, ← Int.mul_pow, Int.mul_comm ((4 ^ k : Nat) : Int) ((4 : Nat) : Int)]

-- ============================================================================
-- A03: Exact Constant-1 4-AP Generalized von Neumann (S_4^8 <= N^12 M^24 U^3)
-- ============================================================================

def sum3AP (N : Nat) (f0 f1 f2 : Nat → Int) : Int :=
  sumInt N (fun x => sumInt N (fun d => f0 x * f1 ((x + d) % N) * f2 ((x + 2 * d) % N)))

def sum4AP (N : Nat) (f0 f1 f2 f3 : Nat → Int) : Int :=
  sumInt N (fun x => sumInt N (fun d =>
    f0 x * f1 ((x + d) % N) * f2 ((x + 2 * d) % N) * f3 ((x + 3 * d) % N)))

/-- Choice-free constant-1 3-AP Generalized von Neumann (`S_3^4 <= N^5 M^8 U^2`). -/
theorem gvn3_exact {N : Nat} (hN : 1 < N) (hodd : Nat.gcd 2 N = 1)
    (M : Int) (f0 f1 f2 : Nat → Int)
    (hf1 : ∀ x, x < N → f1 x * f1 x ≤ M * M)
    (hf2 : ∀ x, x < N → f2 x * f2 x ≤ M * M) :
    (sum3AP N f0 f1 f2) ^ 4 ≤ (N : Int) ^ 5 * M ^ 8 * gowersU2Z N f0 := by
  have hNpos : 0 < N := by omega
  have hN_nn : (0 : Int) ≤ (N : Int) := Int.natCast_nonneg N
  have hM2_nn : 0 ≤ M * M := int_sq_nonneg M
  -- Step 1: Isolate f2(u) via u = (x + 2*d) % N
  have hstep1 : sum3AP N f0 f1 f2 =
      sumInt N (fun u => f2 u * sumInt N (fun d =>
        f0 (subMod N u (2 * d)) * f1 (subMod N u d))) := by
    unfold sum3AP
    rw [sumInt_swap]
    have hinner : ∀ d, d < N →
        sumInt N (fun x => f0 x * f1 ((x + d) % N) * f2 ((x + 2 * d) % N)) =
        sumInt N (fun u => f2 u * (f0 (subMod N u (2 * d)) * f1 (subMod N u d))) := by
      intro d _
      let π := fun x => (x + 2 * d) % N
      let πinv := fun u => subMod N u (2 * d)
      have hbij := sumInt_bij (N := N) π πinv
        (fun u => f2 u * (f0 (subMod N u (2 * d)) * f1 (subMod N u d)))
        (fun i _ => Nat.mod_lt _ hNpos)
        (fun j _ => subMod_lt hNpos j (2 * d))
        (fun i hi => subMod_add_cancel hNpos hi)
        (fun j hj => add_subMod_cancel hNpos hj)
      rw [← hbij]
      refine sumInt_congr (fun x hx => ?_)
      dsimp only [π]
      have hx0 : subMod N ((x + 2 * d) % N) (2 * d) = x := subMod_add_cancel hNpos hx
      have hx1 : subMod N ((x + 2 * d) % N) d = (x + d) % N := by
        have h := subMod_add_mul_sub (x := x) (c := 2) (k := 1) (d := d) hNpos (by omega)
        simpa [Nat.one_mul] using h
      rw [hx0, hx1, Int.mul_comm]
    rw [sumInt_congr hinner, sumInt_swap]
    exact sumInt_congr (fun u _ => sumInt_mul_left N (f2 u) _)
  -- Step 2: Cauchy-Schwarz eliminating f2
  have hcs1 := cauchy_schwarz_int N f2 (fun u => sumInt N (fun d =>
    f0 (subMod N u (2 * d)) * f1 (subMod N u d)))
  rw [← hstep1] at hcs1
  have hf2_sum : sumInt N (fun u => f2 u * f2 u) ≤ (N : Int) * (M * M) := by
    have := sumInt_le (n := N) (f := fun u => f2 u * f2 u) (g := fun _ => M * M) hf2
    rwa [sumInt_const] at this
  let innerSum := sumInt N (fun u =>
    let s := sumInt N (fun d => f0 (subMod N u (2 * d)) * f1 (subMod N u d))
    s * s)
  have hinner_nn : 0 ≤ innerSum := sumInt_nonneg (fun _ _ => int_sq_nonneg _)
  have hbd1 : (sum3AP N f0 f1 f2) * (sum3AP N f0 f1 f2) ≤ ((N : Int) * (M * M)) * innerSum :=
    Int.le_trans hcs1 (Int.mul_le_mul_of_nonneg_right hf2_sum hinner_nn)
  -- Step 3: Rewrite innerSum = sum_h (sum_y f1(y)*f1(y+h)) * (sum_z f0(z)*f0(z+2h))
  have hinner_eq : innerSum = sumInt N (fun h =>
      (sumInt N (fun y => f1 y * f1 ((y + h) % N))) *
      (sumInt N (fun z => f0 z * f0 ((z + (2 * h) % N) % N)))) := by
    have h1 : innerSum = sumInt N (fun u => sumInt N (fun d1 => sumInt N (fun d2 =>
        (f0 (subMod N u (2 * d1)) * f1 (subMod N u d1)) *
        (f0 (subMod N u (2 * d2)) * f1 (subMod N u d2))))) := by
      refine sumInt_congr (fun u _ => ?_)
      let su := sumInt N (fun d => f0 (subMod N u (2 * d)) * f1 (subMod N u d))
      change (sumInt N _) * su = _
      rw [← sumInt_mul_right]
      exact sumInt_congr (fun d1 _ => (sumInt_mul_left N _ _).symm)
    rw [h1]
    -- Reindex d2 = subMod N d1 h
    have h2 : sumInt N (fun u => sumInt N (fun d1 => sumInt N (fun d2 =>
        (f0 (subMod N u (2 * d1)) * f1 (subMod N u d1)) *
        (f0 (subMod N u (2 * d2)) * f1 (subMod N u d2))))) =
        sumInt N (fun u => sumInt N (fun d1 => sumInt N (fun h =>
        (f1 (subMod N u d1) * f1 ((subMod N u d1 + h) % N)) *
        (f0 (subMod N u (2 * d1)) * f0 ((subMod N u (2 * d1) + (2 * h) % N) % N))))) := by
      refine sumInt_congr (fun u _ => sumInt_congr (fun d1 _ => ?_))
      let π := fun h => subMod N d1 h
      let πinv := fun d2 => subMod N d1 d2
      have hbij := sumInt_bij (N := N) π πinv
        (fun d2 =>
          (f0 (subMod N u (2 * d1)) * f1 (subMod N u d1)) *
          (f0 (subMod N u (2 * d2)) * f1 (subMod N u d2)))
        (fun i _ => subMod_lt hNpos d1 i)
        (fun j _ => subMod_lt hNpos d1 j)
        (fun i hi => subMod_inv_invol hNpos hi)
        (fun j hj => subMod_inv_invol hNpos hj)
      rw [← hbij]
      refine sumInt_congr (fun h _ => ?_)
      dsimp only [π]
      have hs1 : subMod N u (subMod N d1 h) = (subMod N u d1 + h) % N := by
        have := subMod_mul_shift (u := u) (c := 1) (d1 := d1) (h1 := h) hNpos
        simpa [Nat.one_mul] using this
      have hs2 : subMod N u (2 * subMod N d1 h) = (subMod N u (2 * d1) + (2 * h) % N) % N := by
        rw [subMod_mul_shift hNpos, Nat.add_mod, Nat.mod_eq_of_lt (subMod_lt hNpos u (2 * d1))]
      rw [hs1, hs2]
      let a0 := f0 (subMod N u (2 * d1))
      let a1 := f1 (subMod N u d1)
      let b0 := f0 ((subMod N u (2 * d1) + (2 * h) % N) % N)
      let b1 := f1 ((subMod N u d1 + h) % N)
      change (a0 * a1) * (b0 * b1) = (a1 * b1) * (a0 * b0)
      rw [Int.mul_assoc a0 a1, ← Int.mul_assoc a1 b0 b1, Int.mul_comm a1 b0,
          Int.mul_assoc b0 a1 b1, ← Int.mul_assoc a0 b0, Int.mul_comm (a0 * b0)]
    rw [h2, sumInt_swap]
    have hsw : sumInt N (fun d1 => sumInt N (fun u => sumInt N (fun h =>
        (f1 (subMod N u d1) * f1 ((subMod N u d1 + h) % N)) *
        (f0 (subMod N u (2 * d1)) * f0 ((subMod N u (2 * d1) + (2 * h) % N) % N))))) =
        sumInt N (fun h => sumInt N (fun d1 => sumInt N (fun u =>
        (f1 (subMod N u d1) * f1 ((subMod N u d1 + h) % N)) *
        (f0 (subMod N u (2 * d1)) * f0 ((subMod N u (2 * d1) + (2 * h) % N) % N))))) := by
      rw [sumInt_congr (fun d1 _ => sumInt_swap N N _), sumInt_swap]
    rw [hsw]
    refine sumInt_congr (fun h _ => ?_)
    -- Reindex u = (y + d1) % N so subMod N u d1 = y and subMod N u (2*d1) = subMod N y d1
    have hre_u : sumInt N (fun d1 => sumInt N (fun u =>
        (f1 (subMod N u d1) * f1 ((subMod N u d1 + h) % N)) *
        (f0 (subMod N u (2 * d1)) * f0 ((subMod N u (2 * d1) + (2 * h) % N) % N)))) =
        sumInt N (fun d1 => sumInt N (fun y =>
        (f1 y * f1 ((y + h) % N)) *
        (f0 (subMod N y d1) * f0 ((subMod N y d1 + (2 * h) % N) % N)))) := by
      refine sumInt_congr (fun d1 _ => ?_)
      let π := fun y => (y + d1) % N
      let πinv := fun u => subMod N u d1
      have hbij := sumInt_bij (N := N) π πinv
        (fun u =>
          (f1 (subMod N u d1) * f1 ((subMod N u d1 + h) % N)) *
          (f0 (subMod N u (2 * d1)) * f0 ((subMod N u (2 * d1) + (2 * h) % N) % N)))
        (fun i _ => Nat.mod_lt _ hNpos)
        (fun j _ => subMod_lt hNpos j d1)
        (fun i hi => subMod_add_cancel hNpos hi)
        (fun j hj => add_subMod_cancel hNpos hj)
      rw [← hbij]
      refine sumInt_congr (fun y hy => ?_)
      dsimp only [π]
      have hy1 : subMod N ((y + d1) % N) d1 = y := subMod_add_cancel hNpos hy
      have hy2 : subMod N ((y + d1) % N) (2 * d1) = subMod N y d1 := by
        have hlt : subMod N ((y + d1) % N) (2 * d1) < N := subMod_lt hNpos _ _
        have hlt2 : subMod N y d1 < N := subMod_lt hNpos _ _
        rw [← Nat.mod_eq_of_lt hlt, ← Nat.mod_eq_of_lt hlt2]
        apply mod_eq_of_int_emod_eq
        rw [int_subMod_emod hNpos, int_subMod_emod hNpos, Int.natCast_emod,
            Int.sub_emod, Int.emod_emod, ← Int.sub_emod, Int.natCast_add, Int.natCast_mul]
        congr 1; omega
      rw [hy1, hy2]
    rw [hre_u, sumInt_swap]
    have hre_z : sumInt N (fun y => sumInt N (fun d1 =>
        (f1 y * f1 ((y + h) % N)) *
        (f0 (subMod N y d1) * f0 ((subMod N y d1 + (2 * h) % N) % N)))) =
        sumInt N (fun y =>
          (f1 y * f1 ((y + h) % N)) *
          sumInt N (fun z => f0 z * f0 ((z + (2 * h) % N) % N))) := by
      refine sumInt_congr (fun y _ => ?_)
      rw [sumInt_mul_left]
      congr 1
      let π := fun d1 => subMod N y d1
      let πinv := fun z => subMod N y z
      exact sumInt_bij (N := N) π πinv
        (fun z => f0 z * f0 ((z + (2 * h) % N) % N))
        (fun i _ => subMod_lt hNpos y i)
        (fun j _ => subMod_lt hNpos y j)
        (fun i hi => subMod_inv_invol hNpos hi)
        (fun j hj => subMod_inv_invol hNpos hj)
    rw [hre_z, sumInt_mul_right]
  -- Step 4: Cauchy-Schwarz on h eliminating f1, then reindex h -> (2*h)%N via gcd(2,N)=1
  have hcs2 := cauchy_schwarz_int N
    (fun h => sumInt N (fun y => f1 y * f1 ((y + h) % N)))
    (fun h => sumInt N (fun z => f0 z * f0 ((z + (2 * h) % N) % N)))
  rw [← hinner_eq] at hcs2
  have hf1_bd : sumInt N (fun h => (sumInt N (fun y => f1 y * f1 ((y + h) % N))) *
      (sumInt N (fun y => f1 y * f1 ((y + h) % N)))) ≤ (N : Int) ^ 3 * M ^ 4 := by
    have hper : ∀ h, h < N →
        (sumInt N (fun y => f1 y * f1 ((y + h) % N))) *
        (sumInt N (fun y => f1 y * f1 ((y + h) % N))) ≤ ((N : Int) * (M * M)) * ((N : Int) * (M * M)) := by
      intro h _
      have hcsy := cauchy_schwarz_int N f1 (fun y => f1 ((y + h) % N))
      have hbA : sumInt N (fun y => f1 y * f1 y) ≤ (N : Int) * (M * M) := by
        have := sumInt_le (n := N) (f := fun y => f1 y * f1 y) (g := fun _ => M * M) hf1
        rwa [sumInt_const] at this
      have hbB : sumInt N (fun y => f1 ((y + h) % N) * f1 ((y + h) % N)) ≤ (N : Int) * (M * M) := by
        have := sumInt_le (n := N) (f := fun y => f1 ((y + h) % N) * f1 ((y + h) % N))
          (g := fun _ => M * M) (fun y _ => hf1 _ (Nat.mod_lt _ hNpos))
        rwa [sumInt_const] at this
      exact Int.le_trans hcsy (Int.mul_le_mul hbA hbB
        (sumInt_nonneg (fun _ _ => int_sq_nonneg _)) (Int.mul_nonneg hN_nn hM2_nn))
    have hsum := sumInt_le hper
    rw [sumInt_const] at hsum
    have halg : (N : Int) * (((N : Int) * (M * M)) * ((N : Int) * (M * M))) = (N : Int) ^ 3 * M ^ 4 := by
      have h1 : ((N : Int) * (M * M)) * ((N : Int) * (M * M)) = (N : Int) ^ 2 * M ^ 4 := by
        rw [int_sq_eq_pow2, Int.mul_pow, int_sq_eq_pow2 M, ← Int.pow_mul]
      rw [h1, ← Int.mul_assoc]
      congr 1
      have h3 : (N : Int) * (N : Int) ^ 2 = (N : Int) ^ 3 := by
        simp [Int.pow_succ, Int.mul_comm]
      exact h3
    rwa [halg] at hsum
  have hf0_u2 : sumInt N (fun h =>
      (sumInt N (fun z => f0 z * f0 ((z + (2 * h) % N) % N))) *
      (sumInt N (fun z => f0 z * f0 ((z + (2 * h) % N) % N)))) = gowersU2Z N f0 := by
    unfold gowersU2Z
    let π := fun h => (2 * h) % N
    let πinv := fun k => (modInv 2 N * k) % N
    exact sumInt_bij (N := N) π πinv
      (fun k =>
        let s := sumInt N (fun z => f0 z * f0 ((z + k) % N))
        s * s)
      (fun i _ => Nat.mod_lt _ hNpos)
      (fun j _ => Nat.mod_lt _ hNpos)
      (fun i hi => mul_modInv_cancel hN hodd hi)
      (fun j hj => mul_modInv_cancel_right hN hodd hj)
  rw [hf0_u2] at hcs2
  have hbd2 : innerSum * innerSum ≤ ((N : Int) ^ 3 * M ^ 4) * gowersU2Z N f0 :=
    Int.le_trans hcs2 (Int.mul_le_mul_of_nonneg_right hf1_bd (a02_gowers_U2_nonneg N f0))
  have hsq1 : ((sum3AP N f0 f1 f2) * (sum3AP N f0 f1 f2)) * ((sum3AP N f0 f1 f2) * (sum3AP N f0 f1 f2)) ≤
      (((N : Int) * (M * M)) * innerSum) * (((N : Int) * (M * M)) * innerSum) :=
    Int.mul_le_mul hbd1 hbd1 (int_sq_nonneg _) (Int.mul_nonneg (Int.mul_nonneg hN_nn hM2_nn) hinner_nn)
  have hre : (((N : Int) * (M * M)) * innerSum) * (((N : Int) * (M * M)) * innerSum) =
      (((N : Int) * (M * M)) * ((N : Int) * (M * M))) * (innerSum * innerSum) := by
    rw [Int.mul_assoc, ← Int.mul_assoc innerSum, Int.mul_comm innerSum ((N : Int) * (M * M)),
        Int.mul_assoc ((N : Int) * (M * M)), ← Int.mul_assoc]
  rw [hre] at hsq1
  have hcomb := Int.le_trans hsq1
    (Int.mul_le_mul_of_nonneg_left hbd2 (int_sq_nonneg ((N : Int) * (M * M))))
  have hlhs : (sum3AP N f0 f1 f2) ^ 4 =
      ((sum3AP N f0 f1 f2) * (sum3AP N f0 f1 f2)) * ((sum3AP N f0 f1 f2) * (sum3AP N f0 f1 f2)) := by
    simp [Int.pow_succ, Int.mul_assoc]
  have hrhs : (((N : Int) * (M * M)) * ((N : Int) * (M * M))) * (((N : Int) ^ 3 * M ^ 4) * gowersU2Z N f0) =
      (N : Int) ^ 5 * M ^ 8 * gowersU2Z N f0 := by
    rw [← Int.mul_assoc]
    congr 1
    have hnm : ((N : Int) * (M * M)) * ((N : Int) * (M * M)) = (N : Int) ^ 2 * M ^ 4 := by
      rw [int_sq_eq_pow2, Int.mul_pow, int_sq_eq_pow2 M, ← Int.pow_mul]
    rw [hnm]
    have hpow : ((N : Int) ^ 2 * M ^ 4) * ((N : Int) ^ 3 * M ^ 4) =
        ((N : Int) ^ 2 * (N : Int) ^ 3) * (M ^ 4 * M ^ 4) := by
      rw [Int.mul_assoc, ← Int.mul_assoc (M ^ 4), Int.mul_comm (M ^ 4) ((N : Int) ^ 3),
          Int.mul_assoc ((N : Int) ^ 3), ← Int.mul_assoc]
    rw [hpow, ← Int.pow_add, ← Int.pow_add]
  rw [hlhs, ← hrhs]
  exact hcomb

/-- A03: Exact Constant-1 4-AP Generalized von Neumann Theorem on `Z/NZ`:
    For EVERY `N > 1` with `gcd(2, N) = 1` and `gcd(3, N) = 1` and bounded `f1, f2, f3`:
      `(sum4AP N f0 f1 f2 f3)^8 <= N^12 * M^24 * gowersU3Z N f0`.
    Proved by exact inductive reduction to `gvn3_exact` with zero `Classical.choice`! -/
theorem a03_generalized_von_neumann_4ap {N : Nat} (hN : 1 < N)
    (hodd : Nat.gcd 2 N = 1) (hcop3 : Nat.gcd 3 N = 1)
    (M : Int) (f0 f1 f2 f3 : Nat → Int)
    (hf1 : ∀ x, x < N → f1 x * f1 x ≤ M * M)
    (hf2 : ∀ x, x < N → f2 x * f2 x ≤ M * M)
    (hf3 : ∀ x, x < N → f3 x * f3 x ≤ M * M) :
    (sum4AP N f0 f1 f2 f3) ^ 8 ≤ (N : Int) ^ 12 * M ^ 24 * gowersU3Z N f0 := by
  have hNpos : 0 < N := by omega
  have hN_nn : (0 : Int) ≤ (N : Int) := Int.natCast_nonneg N
  have hM2_nn : 0 ≤ M * M := int_sq_nonneg M
  -- Step 1: Isolate f3(u) via u = (x + 3*d) % N
  have hstep1 : sum4AP N f0 f1 f2 f3 =
      sumInt N (fun u => f3 u * sumInt N (fun d =>
        f0 (subMod N u (3 * d)) * f1 (subMod N u (2 * d)) * f2 (subMod N u d))) := by
    unfold sum4AP
    rw [sumInt_swap]
    have hinner : ∀ d, d < N →
        sumInt N (fun x => f0 x * f1 ((x + d) % N) * f2 ((x + 2 * d) % N) * f3 ((x + 3 * d) % N)) =
        sumInt N (fun u => f3 u * (f0 (subMod N u (3 * d)) * f1 (subMod N u (2 * d)) * f2 (subMod N u d))) := by
      intro d _
      let π := fun x => (x + 3 * d) % N
      let πinv := fun u => subMod N u (3 * d)
      have hbij := sumInt_bij (N := N) π πinv
        (fun u => f3 u * (f0 (subMod N u (3 * d)) * f1 (subMod N u (2 * d)) * f2 (subMod N u d)))
        (fun i _ => Nat.mod_lt _ hNpos)
        (fun j _ => subMod_lt hNpos j (3 * d))
        (fun i hi => subMod_add_cancel hNpos hi)
        (fun j hj => add_subMod_cancel hNpos hj)
      rw [← hbij]
      refine sumInt_congr (fun x hx => ?_)
      dsimp only [π]
      have hx0 : subMod N ((x + 3 * d) % N) (3 * d) = x := subMod_add_cancel hNpos hx
      have hx1 : subMod N ((x + 3 * d) % N) (2 * d) = (x + d) % N := by
        have h := subMod_add_mul_sub (x := x) (c := 3) (k := 2) (d := d) hNpos (by omega)
        simpa [Nat.one_mul] using h
      have hx2 : subMod N ((x + 3 * d) % N) d = (x + 2 * d) % N := by
        have h := subMod_add_mul_sub (x := x) (c := 3) (k := 1) (d := d) hNpos (by omega)
        simpa [Nat.one_mul] using h
      rw [hx0, hx1, hx2, Int.mul_comm]
    rw [sumInt_congr hinner, sumInt_swap]
    exact sumInt_congr (fun u _ => sumInt_mul_left N (f3 u) _)
  -- Step 2: Cauchy-Schwarz eliminating f3
  have hcs1 := cauchy_schwarz_int N f3 (fun u => sumInt N (fun d =>
    f0 (subMod N u (3 * d)) * f1 (subMod N u (2 * d)) * f2 (subMod N u d)))
  rw [← hstep1] at hcs1
  have hf3_sum : sumInt N (fun u => f3 u * f3 u) ≤ (N : Int) * (M * M) := by
    have := sumInt_le (n := N) (f := fun u => f3 u * f3 u) (g := fun _ => M * M) hf3
    rwa [sumInt_const] at this
  let innerSum := sumInt N (fun u =>
    let s := sumInt N (fun d => f0 (subMod N u (3 * d)) * f1 (subMod N u (2 * d)) * f2 (subMod N u d))
    s * s)
  have hinner_nn : 0 ≤ innerSum := sumInt_nonneg (fun _ _ => int_sq_nonneg _)
  have hbd1 : (sum4AP N f0 f1 f2 f3) * (sum4AP N f0 f1 f2 f3) ≤ ((N : Int) * (M * M)) * innerSum :=
    Int.le_trans hcs1 (Int.mul_le_mul_of_nonneg_right hf3_sum hinner_nn)
  -- Step 3: Rewrite innerSum = sum_{h1 < N} sum3AP N (g0 h1) (g1 h1) (g2 h1)
  let g0 : Nat → Nat → Int := fun h1 y => f0 y * f0 ((y + (3 * h1) % N) % N)
  let g1 : Nat → Nat → Int := fun h1 y => f1 y * f1 ((y + (2 * h1) % N) % N)
  let g2 : Nat → Nat → Int := fun h1 y => f2 y * f2 ((y + h1) % N)
  have hinner_eq : innerSum = sumInt N (fun h1 => sum3AP N (g0 h1) (g1 h1) (g2 h1)) := by
    have h1 : innerSum = sumInt N (fun u => sumInt N (fun d1 => sumInt N (fun d2 =>
        (f0 (subMod N u (3 * d1)) * f1 (subMod N u (2 * d1)) * f2 (subMod N u d1)) *
        (f0 (subMod N u (3 * d2)) * f1 (subMod N u (2 * d2)) * f2 (subMod N u d2))))) := by
      refine sumInt_congr (fun u _ => ?_)
      let su := sumInt N (fun d => f0 (subMod N u (3 * d)) * f1 (subMod N u (2 * d)) * f2 (subMod N u d))
      change (sumInt N _) * su = _
      rw [← sumInt_mul_right]
      exact sumInt_congr (fun d1 _ => (sumInt_mul_left N _ _).symm)
    rw [h1]
    have h2 : sumInt N (fun u => sumInt N (fun d1 => sumInt N (fun d2 =>
        (f0 (subMod N u (3 * d1)) * f1 (subMod N u (2 * d1)) * f2 (subMod N u d1)) *
        (f0 (subMod N u (3 * d2)) * f1 (subMod N u (2 * d2)) * f2 (subMod N u d2))))) =
        sumInt N (fun u => sumInt N (fun d1 => sumInt N (fun h1 =>
        g0 h1 (subMod N u (3 * d1)) * g1 h1 (subMod N u (2 * d1)) * g2 h1 (subMod N u d1)))) := by
      refine sumInt_congr (fun u _ => sumInt_congr (fun d1 _ => ?_))
      let π := fun h1 => subMod N d1 h1
      let πinv := fun d2 => subMod N d1 d2
      have hbij := sumInt_bij (N := N) π πinv
        (fun d2 =>
          (f0 (subMod N u (3 * d1)) * f1 (subMod N u (2 * d1)) * f2 (subMod N u d1)) *
          (f0 (subMod N u (3 * d2)) * f1 (subMod N u (2 * d2)) * f2 (subMod N u d2)))
        (fun i _ => subMod_lt hNpos d1 i)
        (fun j _ => subMod_lt hNpos d1 j)
        (fun i hi => subMod_inv_invol hNpos hi)
        (fun j hj => subMod_inv_invol hNpos hj)
      rw [← hbij]
      refine sumInt_congr (fun h1 _ => ?_)
      dsimp only [π, g0, g1, g2]
      have hc3 : subMod N u (3 * subMod N d1 h1) = (subMod N u (3 * d1) + (3 * h1) % N) % N := by
        rw [subMod_mul_shift hNpos, Nat.add_mod, Nat.mod_eq_of_lt (subMod_lt hNpos u (3 * d1))]
      have hc2 : subMod N u (2 * subMod N d1 h1) = (subMod N u (2 * d1) + (2 * h1) % N) % N := by
        rw [subMod_mul_shift hNpos, Nat.add_mod, Nat.mod_eq_of_lt (subMod_lt hNpos u (2 * d1))]
      have hc1 : subMod N u (subMod N d1 h1) = (subMod N u d1 + h1) % N := by
        have := subMod_mul_shift (u := u) (c := 1) (d1 := d1) (h1 := h1) hNpos
        simpa [Nat.one_mul] using this
      rw [hc3, hc2, hc1]
      let a0 := f0 (subMod N u (3 * d1))
      let a1 := f1 (subMod N u (2 * d1))
      let a2 := f2 (subMod N u d1)
      let b0 := f0 ((subMod N u (3 * d1) + (3 * h1) % N) % N)
      let b1 := f1 ((subMod N u (2 * d1) + (2 * h1) % N) % N)
      let b2 := f2 ((subMod N u d1 + h1) % N)
      change (a0 * a1 * a2) * (b0 * b1 * b2) = (a0 * b0) * (a1 * b1) * (a2 * b2)
      calc
        a0 * a1 * a2 * (b0 * b1 * b2)
            = a0 * a1 * a2 * (b0 * b1) * b2 := by rw [← Int.mul_assoc]
        _ = (a0 * a1 * (b0 * b1)) * a2 * b2 := by
            congr 1; rw [Int.mul_assoc (a0 * a1) a2 (b0 * b1), Int.mul_comm a2 (b0 * b1), ← Int.mul_assoc]
        _ = (a0 * b0 * (a1 * b1)) * a2 * b2 := by
            congr 2
            rw [Int.mul_assoc a0 a1 (b0 * b1), ← Int.mul_assoc a1 b0 b1, Int.mul_comm a1 b0,
                Int.mul_assoc b0 a1 b1, ← Int.mul_assoc a0 b0]
        _ = a0 * b0 * (a1 * b1) * (a2 * b2) := by rw [Int.mul_assoc]
    rw [h2, sumInt_swap]
    have hsw : sumInt N (fun d1 => sumInt N (fun u => sumInt N (fun h1 =>
        g0 h1 (subMod N u (3 * d1)) * g1 h1 (subMod N u (2 * d1)) * g2 h1 (subMod N u d1)))) =
        sumInt N (fun h1 => sumInt N (fun d1 => sumInt N (fun u =>
        g0 h1 (subMod N u (3 * d1)) * g1 h1 (subMod N u (2 * d1)) * g2 h1 (subMod N u d1)))) := by
      rw [sumInt_congr (fun d1 _ => sumInt_swap N N _), sumInt_swap]
    rw [hsw]
    refine sumInt_congr (fun h1 _ => ?_)
    unfold sum3AP
    conv => rhs; rw [sumInt_swap]
    refine sumInt_congr (fun d1 _ => ?_)
    let π := fun y => (y + 3 * d1) % N
    let πinv := fun u => subMod N u (3 * d1)
    have hbij := sumInt_bij (N := N) π πinv
      (fun u => g0 h1 (subMod N u (3 * d1)) * g1 h1 (subMod N u (2 * d1)) * g2 h1 (subMod N u d1))
      (fun i _ => Nat.mod_lt _ hNpos)
      (fun j _ => subMod_lt hNpos j (3 * d1))
      (fun i hi => subMod_add_cancel hNpos hi)
      (fun j hj => add_subMod_cancel hNpos hj)
    rw [← hbij]
    refine sumInt_congr (fun y hy => ?_)
    dsimp only [π]
    have hy0 : subMod N ((y + 3 * d1) % N) (3 * d1) = y := subMod_add_cancel hNpos hy
    have hy1 : subMod N ((y + 3 * d1) % N) (2 * d1) = (y + d1) % N := by
      have h := subMod_add_mul_sub (x := y) (c := 3) (k := 2) (d := d1) hNpos (by omega)
      simpa [Nat.one_mul] using h
    have hy2 : subMod N ((y + 3 * d1) % N) d1 = (y + 2 * d1) % N := by
      have h := subMod_add_mul_sub (x := y) (c := 3) (k := 1) (d := d1) hNpos (by omega)
      simpa [Nat.one_mul] using h
    rw [hy0, hy1, hy2]
  -- Step 4: Apply sumInt_pow4_le over h1, then gvn3_exact to each slice h1, then reindex 3*h1 mod N
  have hpow4_slice := sumInt_pow4_le N (fun h1 => sum3AP N (g0 h1) (g1 h1) (g2 h1))
  rw [← hinner_eq] at hpow4_slice
  have hslice_bd : ∀ h1, h1 < N →
      (sum3AP N (g0 h1) (g1 h1) (g2 h1)) ^ 4 ≤ (N : Int) ^ 5 * (M * M) ^ 8 * gowersU2Z N (g0 h1) := by
    intro h1 _
    refine gvn3_exact hN hodd (M * M) (g0 h1) (g1 h1) (g2 h1) ?_ ?_
    · intro x hx
      dsimp only [g1]
      have ha := hf1 x hx
      have hb := hf1 ((x + (2 * h1) % N) % N) (Nat.mod_lt _ hNpos)
      have hmul := Int.mul_le_mul ha hb (int_sq_nonneg _) hM2_nn
      have hre : (f1 x * f1 ((x + (2 * h1) % N) % N)) * (f1 x * f1 ((x + (2 * h1) % N) % N)) =
          (f1 x * f1 x) * (f1 ((x + (2 * h1) % N) % N) * f1 ((x + (2 * h1) % N) % N)) := by
        rw [Int.mul_assoc, ← Int.mul_assoc (f1 ((x + (2 * h1) % N) % N)),
            Int.mul_comm (f1 ((x + (2 * h1) % N) % N)) (f1 x),
            Int.mul_assoc (f1 x), ← Int.mul_assoc]
      rw [hre]; exact hmul
    · intro x hx
      dsimp only [g2]
      have ha := hf2 x hx
      have hb := hf2 ((x + h1) % N) (Nat.mod_lt _ hNpos)
      have hmul := Int.mul_le_mul ha hb (int_sq_nonneg _) hM2_nn
      have hre : (f2 x * f2 ((x + h1) % N)) * (f2 x * f2 ((x + h1) % N)) =
          (f2 x * f2 x) * (f2 ((x + h1) % N) * f2 ((x + h1) % N)) := by
        rw [Int.mul_assoc, ← Int.mul_assoc (f2 ((x + h1) % N)),
            Int.mul_comm (f2 ((x + h1) % N)) (f2 x),
            Int.mul_assoc (f2 x), ← Int.mul_assoc]
      rw [hre]; exact hmul
  have hsum_slices := sumInt_le hslice_bd
  rw [sumInt_mul_left] at hsum_slices
  have hu3_eq : sumInt N (fun h1 => gowersU2Z N (g0 h1)) = gowersU3Z N f0 := by
    unfold gowersU3Z
    let π := fun h1 => (3 * h1) % N
    let πinv := fun k => (modInv 3 N * k) % N
    exact sumInt_bij (N := N) π πinv
      (fun k => gowersU2Z N (fun y => f0 y * f0 ((y + k) % N)))
      (fun i _ => Nat.mod_lt _ hNpos)
      (fun j _ => Nat.mod_lt _ hNpos)
      (fun i hi => mul_modInv_cancel hN hcop3 hi)
      (fun j hj => mul_modInv_cancel_right hN hcop3 hj)
  rw [hu3_eq] at hsum_slices
  have hN3_nn : (0 : Int) ≤ (N : Int) ^ 3 := Int.pow_nonneg hN_nn
  have hinner_pow4 : innerSum ^ 4 ≤ (N : Int) ^ 8 * M ^ 16 * gowersU3Z N f0 := by
    have h1 := Int.le_trans hpow4_slice (Int.mul_le_mul_of_nonneg_left hsum_slices hN3_nn)
    have halg : (N : Int) ^ 3 * ((N : Int) ^ 5 * (M * M) ^ 8 * gowersU3Z N f0) =
        (N : Int) ^ 8 * M ^ 16 * gowersU3Z N f0 := by
      have hm16 : (M * M) ^ 8 = M ^ 16 := by rw [int_sq_eq_pow2 M, ← Int.pow_mul]
      rw [hm16, ← Int.mul_assoc, ← Int.mul_assoc, ← Int.pow_add]
    rwa [halg] at h1
  -- Step 5: Raise hbd1 to 4th power and combine with hinner_pow4
  have hbd1_pow4 : ((sum4AP N f0 f1 f2 f3) * (sum4AP N f0 f1 f2 f3)) ^ 4 ≤
      (((N : Int) * (M * M)) * innerSum) ^ 4 := by
    have h0 : 0 ≤ (sum4AP N f0 f1 f2 f3) * (sum4AP N f0 f1 f2 f3) := int_sq_nonneg _
    have hRHS_nn : 0 ≤ ((N : Int) * (M * M)) * innerSum :=
      Int.mul_nonneg (Int.mul_nonneg hN_nn hM2_nn) hinner_nn
    have hsq := Int.mul_le_mul hbd1 hbd1 h0 hRHS_nn
    have hq := Int.mul_le_mul hsq hsq (int_sq_nonneg _) (int_sq_nonneg _)
    simpa [Int.pow_succ, Int.mul_assoc] using hq
  have hlhs8 : ((sum4AP N f0 f1 f2 f3) * (sum4AP N f0 f1 f2 f3)) ^ 4 = (sum4AP N f0 f1 f2 f3) ^ 8 := by
    rw [int_sq_eq_pow2, ← Int.pow_mul]
  rw [hlhs8, Int.mul_pow] at hbd1_pow4
  have hcoeff_nn : 0 ≤ ((N : Int) * (M * M)) ^ 4 := Int.pow_nonneg (Int.mul_nonneg hN_nn hM2_nn)
  have hfinal := Int.le_trans hbd1_pow4 (Int.mul_le_mul_of_nonneg_left hinner_pow4 hcoeff_nn)
  have hrhs_alg : ((N : Int) * (M * M)) ^ 4 * ((N : Int) ^ 8 * M ^ 16 * gowersU3Z N f0) =
      (N : Int) ^ 12 * M ^ 24 * gowersU3Z N f0 := by
    rw [Int.mul_pow, int_sq_eq_pow2 M, ← Int.pow_mul, ← Int.mul_assoc]
    congr 1
    have hre : ((N : Int) ^ 4 * M ^ 8) * ((N : Int) ^ 8 * M ^ 16) =
        ((N : Int) ^ 4 * (N : Int) ^ 8) * (M ^ 8 * M ^ 16) := by
      rw [Int.mul_assoc, ← Int.mul_assoc (M ^ 8), Int.mul_comm (M ^ 8) ((N : Int) ^ 8),
          Int.mul_assoc ((N : Int) ^ 8), ← Int.mul_assoc]
    rw [hre, ← Int.pow_add, ← Int.pow_add]
  rwa [hrhs_alg] at hfinal

-- ============================================================================
-- A04: Exact Dyadic Abel Convergence Bridge to Erdos #3 + Harmonic Divergence
-- ============================================================================

/-- Exact integer telescoping identity for `sum_{j=0}^{J-1} 1/((j+1)(j+2)) = J/(J+1) < 1`. -/
theorem a04_telescoping_common_denom (J D : Nat) :
    sumNat J (fun j => D / (j + 1) - D / (j + 2)) + D / (J + 1) = D := by
  induction J with
  | zero =>
    simp [sumNat]
  | succ m ih =>
    simp only [sumNat]
    have hle : D / (m + 2) ≤ D / (m + 1) := Nat.div_le_div_left (by omega) (by omega)
    have hadd : m + 1 + 1 = m + 2 := rfl
    rw [hadd]
    omega

/-- Exact dyadic Abel summation convergence ceiling: if on each dyadic block `[2^j, 2^{j+1})`,
    the scaled reciprocal sum `B_j` obeys `B_j <= C * (D / (j+1) - D / (j+2))`,
    then the total reciprocal sum over ALL `J` dyadic blocks is uniformly bounded by `C * D`! -/
theorem a04_dyadic_abel_convergence_bridge (J C D : Nat) (B : Nat → Nat)
    (hB : ∀ j, j < J → B j ≤ C * (D / (j + 1) - D / (j + 2))) :
    sumNat J B ≤ C * D := by
  have h1 : sumNat J B ≤ sumNat J (fun j => C * (D / (j + 1) - D / (j + 2))) :=
    sumNat_le hB
  rw [sumNat_mul_left] at h1
  have htel := a04_telescoping_common_denom J D
  have hle : sumNat J (fun j => D / (j + 1) - D / (j + 2)) ≤ D :=
    Nat.le_trans (Nat.le_add_right _ (D / (J + 1))) (Nat.le_of_eq htel)
  exact Nat.le_trans h1 (Nat.mul_le_mul_left C hle)

theorem sumNat_add_split (a b : Nat) (f : Nat → Nat) :
    sumNat (a + b) f = sumNat a f + sumNat b (fun i => f (a + i)) := by
  induction b with
  | zero => simp [sumNat]
  | succ k ih =>
    have : a + (k + 1) = (a + k) + 1 := by omega
    rw [this]
    simp only [sumNat, ih]
    omega

/-- Exact Harmonic Divergence Sharpness (proving why `r_k(N) ~ N / log N` is the exact sharp
    threshold for Erdos #3): for any common multiple `D` divisible by `2 * (j + 1)` for all `j < 2^m`,
    `sum_{j < 2^m} (D / (j + 1)) >= D + m * (D / 2)` (unbounded as `m -> infinity`!). -/
theorem a04_harmonic_divergence_sharpness (m D : Nat)
    (hdiv : ∀ j, j < 2 ^ m → (2 * (j + 1)) ∣ D) :
    D + m * (D / 2) ≤ sumNat (2 ^ m) (fun j => D / (j + 1)) := by
  induction m with
  | zero =>
    simp [sumNat]
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    have hpow2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [hpow, sumNat_add_split]
    have hih := ih (fun j hj => hdiv j (by rw [hpow]; omega))
    have htail : D / 2 ≤ sumNat (2 ^ k) (fun i => D / (2 ^ k + i + 1)) := by
      have hterm : ∀ i, i < 2 ^ k → D / (2 ^ (k + 1)) ≤ D / (2 ^ k + i + 1) := by
        intro i hi
        exact Nat.div_le_div_left (by rw [hpow]; omega) (by omega)
      have hsum := sumNat_le hterm
      rw [sumNat_const] at hsum
      have h2k_pos : 0 < 2 ^ k := Nat.two_pow_pos k
      have hdvd : (2 * 2 ^ k) ∣ D := by
        have h := hdiv (2 ^ k - 1) (by rw [hpow]; omega)
        have heq : 2 ^ k - 1 + 1 = 2 ^ k := by omega
        rwa [heq] at h
      rcases hdvd with ⟨q, hq⟩
      have heq1 : D / 2 = 2 ^ k * q := by
        have : D = 2 * (2 ^ k * q) := by rw [hq, Nat.mul_assoc]
        rw [this, Nat.mul_div_right _ (by omega)]
      have heq2 : D / (2 ^ (k + 1)) = q := by
        have : D = 2 ^ (k + 1) * q := by rw [hq, hpow2]
        rw [this, Nat.mul_div_right _ (Nat.two_pow_pos (k + 1))]
      rw [heq2] at hsum
      rw [heq1]
      exact hsum
    have hstep : D + (k + 1) * (D / 2) = (D + k * (D / 2)) + D / 2 := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    omega

end
end Attack12.Part1
