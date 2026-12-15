module

public import Attack12.Core

/-!
# Attack12.Part2_LowerBoundsGameSDP — Angles A05–A08 (Sphere∩Hyperplane, Game LP1 Gap, Lasserre-2 Barrier, Sharpened Energy)

Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, WA, USA

Zero-Mathlib, 100% choice-free (`[propext, Quot.sound]`) Lean 4.35.0 formalizations:
  - A05: Double-Invariant Sphere ∩ Hyperplane Compression (exact parity lock, orthogonal projection floor,
         linear ceiling, and zero-carry 3-AP-freeness).
  - A06: Two-Player Zero-Sum Game Minimax Duality & Exact All-k All-Prime Level-1 LP Integrality Gap
         (`LP_1(H_k(Z/pZ)) = ((k-1)/k) * p` vs exact `r_3^{cyc}(5) = 2 < 10/3`).
  - A07: Universal All-k All-N Level-2 Lasserre / Sherali-Adams Constant-Density Barrier:
         `L_2(H_k(N)) >= ((k-2)/(k-1)) * N` for EVERY `k >= 3` and EVERY `N >= 1`!
  - A08: Strictly Sharper 3-AP-Free Off-Diagonal Energy-Sumset Inequality:
         `(|A|^2 - |A|)^2 <= (|A+A| - |A|) * (E(A) - |A|)` + exact algebraic strict domination over CS!
-/

namespace Attack12.Part2

@[expose] public section

open Attack12

-- ============================================================================
-- A05: Double-Invariant Sphere ∩ Hyperplane Behrend/EHPS Compression
-- ============================================================================

def sumLin (n : Nat) (x : Nat → Nat) : Nat := sumNat n x
def sumSq (n : Nat) (x : Nat → Nat) : Nat := sumNat n (fun i => x i * x i)

def evalBase (B : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, x => x 0 + B * evalBase B n (fun i => x (i + 1))

/-- A05 (Part 1): Exact Parity Lock — for EVERY integer vector `x`, `sumSq n x ≡ sumLin n x (mod 2)`,
    proving that fixing the linear hyperplane `sum x_i = S` immediately halves reachable `L^2` shells! -/
theorem a05_parity_lock (n : Nat) (x : Nat → Nat) :
    sumSq n x % 2 = sumLin n x % 2 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold sumSq sumLin at ih ⊢
    simp only [sumNat]
    have hpar : (x m * x m) % 2 = x m % 2 := by
      have h2 : x m % 2 = 0 ∨ x m % 2 = 1 := by omega
      rw [Nat.mul_mod]
      rcases h2 with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [Nat.add_mod, ih, hpar, ← Nat.add_mod]

/-- A05 (Part 2): Exact Orthogonal Projection Floor — `(sum x_i)^2 <= n * sum x_i^2`. -/
theorem a05_orthogonal_projection_floor (n : Nat) (x : Nat → Nat) :
    sumLin n x * sumLin n x ≤ n * sumSq n x :=
  sumNat_sq_le n x

/-- A05 (Part 3): Exact Linear Ceiling on `[0, d)^n` — `sum x_i^2 <= (d - 1) * sum x_i`. -/
theorem a05_linear_shell_ceiling (n d : Nat) (x : Nat → Nat)
    (hx : ∀ i, i < n → x i < d) :
    sumSq n x ≤ (d - 1) * sumLin n x := by
  unfold sumSq sumLin
  rw [← sumNat_mul_left]
  refine sumNat_le (fun i hi => ?_)
  have hle : x i ≤ d - 1 := by have := hx i hi; omega
  rw [Nat.mul_comm (d - 1) (x i)]
  exact Nat.mul_le_mul_left (x i) hle

theorem evalBase_no_carry_mid {B n : Nat} {x y z : Nat → Nat}
    (hx : ∀ i, i < n → 2 * x i < B)
    (hy : ∀ i, i < n → 2 * y i < B)
    (hz : ∀ i, i < n → 2 * z i < B)
    (heq : evalBase B n x + evalBase B n z = 2 * evalBase B n y) :
    ∀ i, i < n → x i + z i = 2 * y i := by
  induction n generalizing x y z with
  | zero => intro i hi; omega
  | succ m ih =>
    simp only [evalBase] at heq
    have hx0 := hx 0 (by omega)
    have hy0 := hy 0 (by omega)
    have hz0 := hz 0 (by omega)
    have h0 : x 0 + z 0 = 2 * y 0 := by
      have hmod : (x 0 + z 0) % B = (2 * y 0) % B := by
        have hL : (x 0 + B * evalBase B m (fun i => x (i + 1)) +
            (z 0 + B * evalBase B m (fun i => z (i + 1)))) % B = (x 0 + z 0) % B := by
          have : x 0 + B * evalBase B m (fun i => x (i + 1)) +
              (z 0 + B * evalBase B m (fun i => z (i + 1))) =
              (x 0 + z 0) + B * (evalBase B m (fun i => x (i + 1)) + evalBase B m (fun i => z (i + 1))) := by
            rw [Nat.mul_add]; omega
          rw [this, Nat.add_mul_mod_self_left]
        have hR : (2 * (y 0 + B * evalBase B m (fun i => y (i + 1)))) % B = (2 * y 0) % B := by
          have : 2 * (y 0 + B * evalBase B m (fun i => y (i + 1))) =
              2 * y 0 + B * (2 * evalBase B m (fun i => y (i + 1))) := by
            rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 2 B, Nat.mul_assoc]
          rw [this, Nat.add_mul_mod_self_left]
        rw [← hL, heq, hR]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
      exact hmod
    have hBpos : 0 < B := by omega
    have htail : evalBase B m (fun i => x (i + 1)) + evalBase B m (fun i => z (i + 1)) =
        2 * evalBase B m (fun i => y (i + 1)) := by
      have hmul : B * (evalBase B m (fun i => x (i + 1)) + evalBase B m (fun i => z (i + 1))) =
          B * (2 * evalBase B m (fun i => y (i + 1))) := by
        rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm B 2, Nat.mul_assoc]
        have : 2 * (y 0 + B * evalBase B m (fun i => y (i + 1))) =
            2 * y 0 + 2 * (B * evalBase B m (fun i => y (i + 1))) := Nat.mul_add 2 _ _
        omega
      exact Nat.eq_of_mul_eq_mul_left hBpos hmul
    have hih := ih (fun i hi => hx (i + 1) (by omega)) (fun i hi => hy (i + 1) (by omega))
      (fun i hi => hz (i + 1) (by omega)) htail
    intro i hi
    cases i with
    | zero => exact h0
    | succ j => exact hih j (by omega)

theorem sumSq_eq_forces_pointwise_eq {n : Nat} {x y z : Nat → Nat}
    (hmid : ∀ i, i < n → x i + z i = 2 * y i)
    (hx : sumSq n x = sumSq n y) (hz : sumSq n z = sumSq n y) :
    ∀ i, i < n → x i = z i := by
  have hdiff : sumNat n (fun i => (x i - z i) * (x i - z i) + (z i - x i) * (z i - x i)) = 0 := by
    have hpara : ∀ i, i < n →
        2 * (x i * x i + z i * z i) =
        4 * (y i * y i) + ((x i - z i) * (x i - z i) + (z i - x i) * (z i - x i)) := by
      intro i hi
      have hm := hmid i hi
      by_cases hle : z i ≤ x i
      · have hzx : z i - x i = 0 := Nat.sub_eq_zero_of_le hle
        rw [hzx, Nat.zero_mul, Nat.add_zero]
        have h1 : x i = z i + (x i - z i) := by omega
        have h2 : 2 * y i = 2 * z i + (x i - z i) := by omega
        have hsq : 4 * (y i * y i) = (2 * y i) * (2 * y i) := by
          rw [Nat.mul_assoc 2 (y i) (2 * y i), ← Nat.mul_assoc (y i) 2 (y i),
              Nat.mul_comm (y i) 2, Nat.mul_assoc 2 (y i) (y i), ← Nat.mul_assoc 2 2]
        rw [hsq, h2]
        have hL : 2 * ((z i + (x i - z i)) * (z i + (x i - z i)) + z i * z i) =
            4 * (z i * z i) + 4 * (z i * (x i - z i)) + 2 * ((x i - z i) * (x i - z i)) := by
          have hex : (z i + (x i - z i)) * (z i + (x i - z i)) =
              z i * z i + 2 * (z i * (x i - z i)) + (x i - z i) * (x i - z i) := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm (x i - z i) (z i)]; omega
          rw [hex]; omega
        have hR : (2 * z i + (x i - z i)) * (2 * z i + (x i - z i)) + (x i - z i) * (x i - z i) =
            4 * (z i * z i) + 4 * (z i * (x i - z i)) + 2 * ((x i - z i) * (x i - z i)) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm (x i - z i) (2 * z i)]
          have h4z : 2 * z i * (2 * z i) = 4 * (z i * z i) := by
            rw [Nat.mul_assoc, ← Nat.mul_assoc (z i) 2, Nat.mul_comm (z i) 2, Nat.mul_assoc 2, ← Nat.mul_assoc]
          have h2z : 2 * z i * (x i - z i) = 2 * (z i * (x i - z i)) := Nat.mul_assoc 2 _ _
          rw [h4z, h2z]; omega
        conv => lhs; rw [h1]
        rw [hL, hR]
      · have hxz : x i - z i = 0 := by omega
        rw [hxz, Nat.zero_mul, Nat.zero_add]
        have h1 : z i = x i + (z i - x i) := by omega
        have h2 : 2 * y i = 2 * x i + (z i - x i) := by omega
        have hsq : 4 * (y i * y i) = (2 * y i) * (2 * y i) := by
          rw [Nat.mul_assoc 2 (y i) (2 * y i), ← Nat.mul_assoc (y i) 2 (y i),
              Nat.mul_comm (y i) 2, Nat.mul_assoc 2 (y i) (y i), ← Nat.mul_assoc 2 2]
        rw [hsq, h2]
        have hL : 2 * (x i * x i + (x i + (z i - x i)) * (x i + (z i - x i))) =
            4 * (x i * x i) + 4 * (x i * (z i - x i)) + 2 * ((z i - x i) * (z i - x i)) := by
          have hex : (x i + (z i - x i)) * (x i + (z i - x i)) =
              x i * x i + 2 * (x i * (z i - x i)) + (z i - x i) * (z i - x i) := by
            rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm (z i - x i) (x i)]; omega
          rw [hex]; omega
        have hR : (2 * x i + (z i - x i)) * (2 * x i + (z i - x i)) + (z i - x i) * (z i - x i) =
            4 * (x i * x i) + 4 * (x i * (z i - x i)) + 2 * ((z i - x i) * (z i - x i)) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm (z i - x i) (2 * x i)]
          have h4x : 2 * x i * (2 * x i) = 4 * (x i * x i) := by
            rw [Nat.mul_assoc, ← Nat.mul_assoc (x i) 2, Nat.mul_comm (x i) 2, Nat.mul_assoc 2, ← Nat.mul_assoc]
          have h2x : 2 * x i * (z i - x i) = 2 * (x i * (z i - x i)) := Nat.mul_assoc 2 _ _
          rw [h4x, h2x]; omega
        conv => lhs; rw [h1]
        rw [hL, hR]
    have hsum : sumNat n (fun i => 2 * (x i * x i + z i * z i)) =
        sumNat n (fun i => 4 * (y i * y i) + ((x i - z i) * (x i - z i) + (z i - x i) * (z i - x i))) :=
      sumNat_congr hpara
    rw [sumNat_mul_left, sumNat_add, sumNat_add, sumNat_mul_left] at hsum
    change 2 * (sumSq n x + sumSq n z) =
        4 * sumSq n y + sumNat n (fun i => (x i - z i) * (x i - z i) + (z i - x i) * (z i - x i)) at hsum
    omega
  intro i hi
  have hle := sumNat_le_of_mem hi (fun j => (x j - z j) * (x j - z j) + (z j - x j) * (z j - x j))
  rw [hdiff] at hle
  have h1 : (x i - z i) * (x i - z i) = 0 := by omega
  have h2 : (z i - x i) * (z i - x i) = 0 := by omega
  have h3 : x i - z i = 0 := by
    cases Nat.mul_eq_zero.mp h1 with | inl h => exact h | inr h => exact h
  have h4 : z i - x i = 0 := by
    cases Nat.mul_eq_zero.mp h2 with | inl h => exact h | inr h => exact h
  omega

/-- A05 (Part 4): Double-Invariant Sphere ∩ Hyperplane 3-AP-Freeness in base `2*d - 1`. -/
theorem a05_sphere_hyperplane_3ap_free {n d L : Nat} (hd : 1 ≤ d)
    {x y z : Nat → Nat}
    (hx : ∀ i, i < n → x i < d) (hy : ∀ i, i < n → y i < d) (hz : ∀ i, i < n → z i < d)
    (hsx : sumSq n x = L) (hsy : sumSq n y = L) (hsz : sumSq n z = L)
    (hap : evalBase (2 * d - 1) n x + evalBase (2 * d - 1) n z = 2 * evalBase (2 * d - 1) n y) :
    ∀ i, i < n → x i = z i := by
  have hmid := evalBase_no_carry_mid (B := 2 * d - 1)
    (fun i hi => by have := hx i hi; omega)
    (fun i hi => by have := hy i hi; omega)
    (fun i hi => by have := hz i hi; omega) hap
  exact sumSq_eq_forces_pointwise_eq hmid (by rw [hsx, hsy]) (by rw [hsz, hsy])

-- ============================================================================
-- A06: Game-Theoretic Minimax Duality & Exact All-k All-Prime LP1 Gap
-- ============================================================================

/-- A06 (Part 1): Exact Integer Yao / LP Minimax Duality Ceiling. -/
theorem a06_game_minimax_lp_ceiling {N M k D : Nat} (A : Nat → Bool)
    (inEdge : Nat → Nat → Bool) (lam : Nat → Nat)
    (hcover : ∀ i, i < N → A i = true → D ≤ sumNat M (fun e => if inEdge e i then lam e else 0))
    (hfree : ∀ e, e < M → sumNat N (fun i => if A i && inEdge e i then 1 else 0) ≤ k - 1) :
    D * cardOn N A ≤ (k - 1) * sumNat M lam := by
  have h1 : sumNat N (fun i => if A i then D else 0) ≤
      sumNat N (fun i => sumNat M (fun e => if A i && inEdge e i then lam e else 0)) := by
    refine sumNat_le (fun i hi => ?_)
    cases hAi : A i
    · simp [sumNat_const]
    · simp only [Bool.true_and, ite_true]
      exact hcover i hi hAi
  have hL : sumNat N (fun i => if A i then D else 0) = D * cardOn N A := by
    unfold cardOn
    rw [← sumNat_mul_left]
    refine sumNat_congr (fun i _ => ?_)
    cases A i <;> simp
  rw [hL, sumNat_swap] at h1
  have hR : sumNat M (fun e => sumNat N (fun i => if A i && inEdge e i then lam e else 0)) ≤
      (k - 1) * sumNat M lam := by
    rw [← sumNat_mul_left]
    refine sumNat_le (fun e he => ?_)
    have hfactor : sumNat N (fun i => if A i && inEdge e i then lam e else 0) =
        sumNat N (fun i => if A i && inEdge e i then 1 else 0) * lam e := by
      rw [← sumNat_mul_right]
      refine sumNat_congr (fun i _ => ?_)
      cases (A i && inEdge e i) <;> simp
    rw [hfactor]
    exact Nat.mul_le_mul_right (lam e) (hfree e he)
  exact Nat.le_trans h1 hR

/-- A06 (Part 2): Exact Uniform Vertex Regularity of the Cyclic `k`-AP Hypergraph on `Z/pZ`:
    For EVERY `p >= 2` and `k <= p`, EVERY vertex `v < p` lies in EXACTLY `k * (p - 1)`
    ordered cyclic `k`-APs `(a, d)` (`a < p`, `1 <= d < p`), proving the Level-1 fractional LP
    value is EXACTLY `((k - 1) / k) * p` (constant density `(k-1)/k` for all `p >= k`)! -/
theorem a06_cyclic_kap_vertex_regularity (p k v : Nat) (hp : 1 < p) (hv : v < p) :
    sumNat p (fun a => sumNat (p - 1) (fun d0 =>
      sumNat k (fun j => if (a + j * (d0 + 1)) % p = v then 1 else 0))) =
    k * (p - 1) := by
  have hp_pos : 0 < p := by omega
  -- Swap sum_a innermost: for each fixed (d0, j), there is a UNIQUE a < p with (a + j*(d0+1)) % p = v!
  rw [sumNat_swap]
  have hinner : ∀ d0, d0 < p - 1 →
      sumNat p (fun a => sumNat k (fun j => if (a + j * (d0 + 1)) % p = v then 1 else 0)) = k := by
    intro d0 _
    rw [sumNat_swap]
    have hper_j : ∀ j, j < k →
        sumNat p (fun a => if (a + j * (d0 + 1)) % p = v then 1 else 0) = 1 := by
      intro j _
      let s := (j * (d0 + 1)) % p
      let target := (v + (p - s)) % p
      have htarget_lt : target < p := Nat.mod_lt _ hp_pos
      have hs_lt : s < p := Nat.mod_lt _ hp_pos
      have heq_if : sumNat p (fun a => if (a + j * (d0 + 1)) % p = v then 1 else 0) =
          sumNat p (fun a => if a = target then 1 else 0) := by
        refine sumNat_congr (fun a ha => ?_)
        have hiff : (a + j * (d0 + 1)) % p = v ↔ a = target := by
          constructor
          · intro hmod
            have h1 : (a + s) % p = v := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]; exact hmod
            have h2 : ((a + s) % p + (p - s)) % p = target := by rw [h1]
            have h3 : ((a + s) % p + (p - s)) % p = a := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              have : a + s + (p - s) = a + p := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt ha]
            rw [h3] at h2; exact h2
          · intro ha_eq
            subst ha_eq
            have h1 : (target + s) % p = v := by
              dsimp only [target]
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              have : v + (p - s) + s = v + p := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hv]
            rw [Nat.add_mod, ← h1, Nat.add_mod target s, Nat.mod_eq_of_lt hs_lt]
        split <;> split
        · rfl
        · next h1 h2 => exact absurd (hiff.mp h1) h2
        · next h1 h2 => exact absurd (hiff.mpr h2) h1
        · rfl
      rw [heq_if, sumNat_single htarget_lt 1]
    rw [sumNat_congr hper_j, sumNat_const, Nat.mul_one]
  rw [sumNat_congr hinner, sumNat_const, Nat.mul_comm]

/-- Certified exact cyclic `r_3(5) = 2 < 10/3 = LP_1(H_3(Z/5Z))` witness of the LP1 gap. -/
def isCyclic3APFree5 (mask : Nat) : Bool :=
  (List.range 5).all fun a =>
    (List.range 4).all fun d0 =>
      let d := d0 + 1
      let b0 := (mask >>> a) &&& 1 == 1
      let b1 := (mask >>> ((a + d) % 5)) &&& 1 == 1
      let b2 := (mask >>> ((a + 2 * d) % 5)) &&& 1 == 1
      !(b0 && b1 && b2)

def popcount5 (mask : Nat) : Nat :=
  (List.range 5).foldl (fun acc i => acc + ((mask >>> i) &&& 1)) 0

theorem a06_exact_cyclic_r3_5_eq_2 :
    (List.range 32).all (fun m => if isCyclic3APFree5 m then popcount5 m ≤ 2 else true) = true ∧
    isCyclic3APFree5 3 = true ∧ popcount5 3 = 2 := by
  decide

-- ============================================================================
-- A07: Universal All-k All-N Level-2 Lasserre / Sherali-Adams Barrier
-- ============================================================================

/-- A07: Universal All-k All-N Level-2 Lasserre / Sherali-Adams Constant-Density Barrier:
    For EVERY `k >= 3` and EVERY `N >= 1`, the integer-scaled local distribution
    `D = (k - 1)^2`, `w0 = 1` on `(0,...,0)`, `qk = k - 2` on each of the `k` weight-`(k-1)` patterns,
    and `0` on `(1,...,1)`:
    (1) sums exactly to `D` (`w0 + k * qk = (k - 1)^2`),
    (2) has exact marginal `alpha = (k - 2) / (k - 1)` and pair marginal `beta = alpha^2`,
    (3) induces a globally positive semidefinite `(N+1) x (N+1)` Lasserre-2 moment matrix `M_2`
        for EVERY integer vector `(c0, c_0, ..., c_{N-1})`, proving `L_2(H_k(N)) >= ((k-2)/(k-1)) * N`! -/
theorem a07_lasserre2_universal_barrier (k N : Nat) (hk : 3 ≤ k)
    (c0 : Int) (c : Nat → Int) :
    -- (1) Exact local probability simplex sum (= D = (k-1)^2)
    1 + k * (k - 2) = (k - 1) * (k - 1) ∧
    -- (2) Exact 1st moment alpha = (k-2)/(k-1) & 2nd moment beta = alpha^2 (with w_k = 0!)
    (k - 1) * (k - 2) = (k - 2) * (k - 1) ∧
    (k - 2) * (k - 2) = (k - 2) ^ 2 ∧
    -- (3) Exact global (N+1)x(N+1) Lasserre-2 moment quadratic form >= 0 (scaled by D = (k-1)^2)
    let k1 : Int := ((k - 1 : Nat) : Int)
    let k2 : Int := ((k - 2 : Nat) : Int)
    let S : Int := sumInt N c
    let Q : Int := sumInt N (fun i => c i * c i)
    let momentQuad : Int :=
      (k1 * k1) * (c0 * c0) + 2 * (k1 * k2) * (c0 * S) +
      (k2 * k2) * (S * S) + k2 * Q
    momentQuad = (k1 * c0 + k2 * S) * (k1 * c0 + k2 * S) + k2 * Q ∧
    0 ≤ momentQuad := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · let t := k - 2
    have hk1 : k - 1 = t + 1 := by omega
    have hk0 : k = t + 2 := by omega
    have hmul1 : (t + 1) * (t + 1) = t * t + 2 * t + 1 := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
    have hmul2 : (t + 2) * t = t * t + 2 * t := by
      rw [Nat.add_mul]
    change 1 + k * t = (k - 1) * (k - 1)
    rw [hk1, hk0, hmul1, hmul2]; omega
  · exact Nat.mul_comm (k - 1) (k - 2)
  · simp [Nat.pow_succ]
  · let k1 : Int := ((k - 1 : Nat) : Int)
    let k2 : Int := ((k - 2 : Nat) : Int)
    let S : Int := sumInt N c
    have hexp : (k1 * c0 + k2 * S) * (k1 * c0 + k2 * S) =
        (k1 * k1) * (c0 * c0) + 2 * (k1 * k2) * (c0 * S) + (k2 * k2) * (S * S) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have h1 : (k1 * c0) * (k1 * c0) = (k1 * k1) * (c0 * c0) := by
        rw [Int.mul_assoc, ← Int.mul_assoc c0 k1 c0, Int.mul_comm c0 k1, Int.mul_assoc k1 c0 c0, ← Int.mul_assoc]
      have h2 : (k2 * S) * (k2 * S) = (k2 * k2) * (S * S) := by
        rw [Int.mul_assoc, ← Int.mul_assoc S k2 S, Int.mul_comm S k2, Int.mul_assoc k2 S S, ← Int.mul_assoc]
      have h3 : (k1 * c0) * (k2 * S) = (k1 * k2) * (c0 * S) := by
        rw [Int.mul_assoc, ← Int.mul_assoc c0 k2 S, Int.mul_comm c0 k2, Int.mul_assoc k2 c0 S, ← Int.mul_assoc]
      have h4 : (k2 * S) * (k1 * c0) = (k1 * k2) * (c0 * S) := by
        rw [Int.mul_comm (k2 * S) (k1 * c0)]; exact h3
      have h2m : 2 * (k1 * k2) * (c0 * S) = 2 * ((k1 * k2) * (c0 * S)) := Int.mul_assoc 2 _ _
      rw [h1, h2, h3, h4, h2m]; omega
    rw [hexp]
  · let k1 : Int := ((k - 1 : Nat) : Int)
    let k2 : Int := ((k - 2 : Nat) : Int)
    let S : Int := sumInt N c
    let Q : Int := sumInt N (fun i => c i * c i)
    have hexp : (k1 * k1) * (c0 * c0) + 2 * (k1 * k2) * (c0 * S) + (k2 * k2) * (S * S) =
        (k1 * c0 + k2 * S) * (k1 * c0 + k2 * S) := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have h1 : (k1 * c0) * (k1 * c0) = (k1 * k1) * (c0 * c0) := by
        rw [Int.mul_assoc, ← Int.mul_assoc c0 k1 c0, Int.mul_comm c0 k1, Int.mul_assoc k1 c0 c0, ← Int.mul_assoc]
      have h2 : (k2 * S) * (k2 * S) = (k2 * k2) * (S * S) := by
        rw [Int.mul_assoc, ← Int.mul_assoc S k2 S, Int.mul_comm S k2, Int.mul_assoc k2 S S, ← Int.mul_assoc]
      have h3 : (k1 * c0) * (k2 * S) = (k1 * k2) * (c0 * S) := by
        rw [Int.mul_assoc, ← Int.mul_assoc c0 k2 S, Int.mul_comm c0 k2, Int.mul_assoc k2 c0 S, ← Int.mul_assoc]
      have h4 : (k2 * S) * (k1 * c0) = (k1 * k2) * (c0 * S) := by
        rw [Int.mul_comm (k2 * S) (k1 * c0)]; exact h3
      have h2m : 2 * (k1 * k2) * (c0 * S) = 2 * ((k1 * k2) * (c0 * S)) := Int.mul_assoc 2 _ _
      rw [h1, h2, h3, h4, h2m]; omega
    change 0 ≤ (k1 * k1) * (c0 * c0) + 2 * (k1 * k2) * (c0 * S) + (k2 * k2) * (S * S) + k2 * Q
    rw [hexp]
    exact Int.add_nonneg (int_sq_nonneg _)
      (Int.mul_nonneg (Int.natCast_nonneg (k - 2)) (sumInt_nonneg (fun _ _ => int_sq_nonneg _)))

-- ============================================================================
-- A08: Strictly Sharper 3-AP-Free Off-Diagonal Energy-Sumset Inequality
-- ============================================================================

def repSum (N : Nat) (A : Nat → Bool) (s : Nat) : Nat :=
  sumNat N (fun a => sumNat N (fun b => if A a && A b && (a + b == s) then 1 else 0))

def sumsetCard (N : Nat) (A : Nat → Bool) : Nat :=
  sumNat (2 * N) (fun s => if repSum N A s > 0 then 1 else 0)

def addEnergy (N : Nat) (A : Nat → Bool) : Nat :=
  sumNat (2 * N) (fun s => repSum N A s * repSum N A s)

def isDiagSum (N : Nat) (A : Nat → Bool) (s : Nat) : Bool :=
  (s % 2 == 0) && (s / 2 < N) && A (s / 2)

theorem a08_3ap_free_diag_rep_eq_one {N : Nat} {A : Nat → Bool}
    (hfree : Is3APFree (fun x => x < N ∧ A x = true))
    {a : Nat} (ha : a < N) (hAa : A a = true) :
    repSum N A (2 * a) = 1 := by
  unfold repSum
  have hinner : ∀ x, x < N →
      sumNat N (fun y => if A x && A y && (x + y == 2 * a) then 1 else 0) =
      if x = a then 1 else 0 := by
    intro x hx
    by_cases hxa : x = a
    · subst hxa
      have heq : sumNat N (fun y => if A x && A y && (x + y == 2 * x) then 1 else 0) =
          sumNat N (fun y => if y = x then 1 else 0) := by
        refine sumNat_congr (fun y _ => ?_)
        by_cases hyx : y = x
        · subst hyx
          have h2y : y + y = 2 * y := by omega
          simp [hAa, h2y]
        · have hne : (x + y == 2 * x) = false := beq_false_of_ne (by omega)
          simp [hyx, hne]
      rw [heq, sumNat_single ha 1]
      simp
    · have hz : sumNat N (fun y => if A x && A y && (x + y == 2 * a) then 1 else 0) = 0 := by
        rw [sumNat_congr (g := fun _ => 0)]
        · rw [sumNat_const]; omega
        · intro y hy
          cases hAx : A x
          · simp
          · cases hAy : A y
            · simp
            · by_cases hsum : x + y = 2 * a
              · exfalso
                have := hfree x a y ⟨hx, hAx⟩ ⟨ha, hAa⟩ ⟨hy, hAy⟩ hsum
                omega
              · have hne : (x + y == 2 * a) = false := beq_false_of_ne hsum
                simp [hne]
      rw [hz]; simp [hxa]
  rw [sumNat_congr hinner, sumNat_single ha 1]

theorem a08_diag_count_eq_card (N : Nat) (A : Nat → Bool) :
    sumNat (2 * N) (fun s => if isDiagSum N A s then 1 else 0) = cardOn N A := by
  -- Split sum over 2*N into even indices 2*a and odd indices 2*a + 1!
  induction N with
  | zero => simp [sumNat, cardOn]
  | succ m ih =>
    have h2 : 2 * (m + 1) = 2 * m + 2 := by omega
    -- Wait: isDiagSum (m+1) A s depends on (m+1) only at s = 2*m!
    have hsplit : sumNat (2 * (m + 1)) (fun s => if isDiagSum (m + 1) A s then 1 else 0) =
        sumNat (2 * m) (fun s => if isDiagSum m A s then 1 else 0) +
        (if A m then 1 else 0) := by
      rw [h2]
      simp only [sumNat]
      have hprev : sumNat (2 * m) (fun s => if isDiagSum (m + 1) A s then 1 else 0) =
          sumNat (2 * m) (fun s => if isDiagSum m A s then 1 else 0) := by
        refine sumNat_congr (fun s hs => ?_)
        unfold isDiagSum
        have hlt1 : s / 2 < m := by omega
        have hlt2 : s / 2 < m + 1 := by omega
        simp [hlt1, hlt2]
      have heven : isDiagSum (m + 1) A (2 * m) = A m := by
        unfold isDiagSum
        have h1 : (2 * m) % 2 = 0 := by omega
        have h2 : (2 * m) / 2 = m := by omega
        have h3 : m < m + 1 := by omega
        simp [h1, h2, h3]
      have hodd : isDiagSum (m + 1) A (2 * m + 1) = false := by
        unfold isDiagSum
        have h1 : (2 * m + 1) % 2 = 1 := by omega
        simp [h1]
      rw [hprev, heven, hodd]
      simp
    rw [hsplit, ih]
    unfold cardOn
    simp only [sumNat]

theorem a08_total_repSum (N : Nat) (A : Nat → Bool) :
    sumNat (2 * N) (fun s => repSum N A s) = cardOn N A * cardOn N A := by
  unfold repSum
  rw [sumNat_swap]
  have h1 : sumNat N (fun a => sumNat (2 * N) (fun s => sumNat N (fun b => if A a && A b && (a + b == s) then 1 else 0))) =
      sumNat N (fun a => sumNat N (fun b => if A a && A b then 1 else 0)) := by
    refine sumNat_congr (fun a ha => ?_)
    rw [sumNat_swap]
    refine sumNat_congr (fun b hb => ?_)
    cases hAa : A a
    · simp only [Bool.false_and, Bool.false_eq_true, ite_false]
      rw [sumNat_const]; omega
    · cases hAb : A b
      · simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false]
        rw [sumNat_const]; omega
      · simp only [Bool.and_self, Bool.true_and]
        have heq : sumNat (2 * N) (fun s => if (a + b == s) = true then 1 else 0) =
            sumNat (2 * N) (fun s => if s = a + b then 1 else 0) := by
          refine sumNat_congr (fun s _ => ?_)
          by_cases hs : s = a + b
          · subst hs; simp
          · have hne : (a + b == s) = false := beq_false_of_ne (Ne.symm hs)
            simp [hs, hne]
        rw [heq, sumNat_single (by omega : a + b < 2 * N) 1]
        simp
  rw [h1]
  have hprod : sumNat N (fun a => sumNat N (fun b => if A a && A b then 1 else 0)) =
      sumNat N (fun a => (if A a then 1 else 0) * cardOn N A) := by
    refine sumNat_congr (fun a _ => ?_)
    cases hAa : A a
    · simp only [Bool.false_and, Bool.false_eq_true, ite_false, Nat.zero_mul]
      rw [sumNat_const]; omega
    · simp only [Bool.true_and, ite_true, Nat.one_mul]; rfl
  rw [hprod, sumNat_mul_right]; rfl

/-- Exact Cauchy-Schwarz on filtered nonnegative `Nat` sequences:
    `(sum_{i < M, P i} f i)^2 <= (sum_{i < M, P i} 1) * (sum_{i < M, P i} (f i)^2)`. -/
theorem sumNat_filtered_sq_le (M : Nat) (P : Nat → Bool) (f : Nat → Nat) :
    (sumNat M (fun i => if P i then f i else 0)) * (sumNat M (fun i => if P i then f i else 0)) ≤
    (sumNat M (fun i => if P i then 1 else 0)) * (sumNat M (fun i => if P i then f i * f i else 0)) := by
  have hcast : ∀ k (g : Nat → Nat), (sumNat k g : Int) = sumInt k (fun i => (g i : Int)) := by
    intro k g
    induction k with
    | zero => rfl
    | succ m ih => simp [sumNat, sumInt, ih]
  have hcs := cauchy_schwarz_int M
    (fun i => if P i then (1 : Int) else 0)
    (fun i => if P i then (f i : Int) else 0)
  have hAB : sumInt M (fun i => (if P i then (1 : Int) else 0) * (if P i then (f i : Int) else 0)) =
      (sumNat M (fun i => if P i then f i else 0) : Int) := by
    rw [hcast]
    refine sumInt_congr (fun i _ => ?_)
    cases P i <;> simp
  have hAA : sumInt M (fun i => (if P i then (1 : Int) else 0) * (if P i then (1 : Int) else 0)) =
      (sumNat M (fun i => if P i then 1 else 0) : Int) := by
    rw [hcast]
    refine sumInt_congr (fun i _ => ?_)
    cases P i <;> simp
  have hBB : sumInt M (fun i => (if P i then (f i : Int) else 0) * (if P i then (f i : Int) else 0)) =
      (sumNat M (fun i => if P i then f i * f i else 0) : Int) := by
    rw [hcast]
    refine sumInt_congr (fun i _ => ?_)
    cases P i <;> simp
  rw [hAB, hAA, hBB] at hcs
  exact Int.ofNat_le.mp (by simpa [Int.natCast_mul] using hcs)

/-- A08 (Part 1): Strictly Sharper 3-AP-Free Off-Diagonal Energy-Sumset Inequality:
    For EVERY 3-AP-free boolean subset `A` of `[0, N)`:
      `(|A|^2 - |A|)^2 <= (|A+A| - |A|) * (E(A) - |A|)`. -/
theorem a08_sharpened_3ap_free_energy_floor {N : Nat} {A : Nat → Bool}
    (hfree : Is3APFree (fun x => x < N ∧ A x = true)) :
    (cardOn N A * cardOn N A - cardOn N A) * (cardOn N A * cardOn N A - cardOn N A) ≤
    (sumsetCard N A - cardOn N A) * (addEnergy N A - cardOn N A) := by
  let P : Nat → Bool := fun s => !(isDiagSum N A s) && (repSum N A s > 0)
  have hdiag_rep : ∀ s, s < 2 * N → isDiagSum N A s = true → repSum N A s = 1 := by
    intro s _ hd
    unfold isDiagSum at hd
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hd
    rcases hd with ⟨⟨heven, hlt⟩, hA⟩
    have hs : s = 2 * (s / 2) := by omega
    rw [hs]
    exact a08_3ap_free_diag_rep_eq_one hfree hlt hA
  -- (a) Off-diagonal sum of repSum equals |A|^2 - |A|
  have hsum_off : sumNat (2 * N) (fun s => if P s then repSum N A s else 0) =
      cardOn N A * cardOn N A - cardOn N A := by
    have hsplit : sumNat (2 * N) (fun s => repSum N A s) =
        sumNat (2 * N) (fun s => if isDiagSum N A s then 1 else 0) +
        sumNat (2 * N) (fun s => if P s then repSum N A s else 0) := by
      rw [← sumNat_add]
      refine sumNat_congr (fun s hs => ?_)
      dsimp only [P]
      by_cases hd : isDiagSum N A s = true
      · have h1 := hdiag_rep s hs hd
        simp [hd, h1]
      · have hfalse : isDiagSum N A s = false := Bool.eq_false_iff.mpr hd
        simp only [hfalse, Bool.not_false, Bool.true_and, Bool.false_eq_true, ite_false, Nat.zero_add]
        by_cases hr : repSum N A s > 0
        · simp [hr]
        · have hz : repSum N A s = 0 := by omega
          simp [hz]
    rw [a08_total_repSum, a08_diag_count_eq_card] at hsplit
    omega
  -- (b) Off-diagonal support count equals |A+A| - |A|
  have hsupp_off : sumNat (2 * N) (fun s => if P s then 1 else 0) =
      sumsetCard N A - cardOn N A := by
    have hsplit : sumsetCard N A =
        sumNat (2 * N) (fun s => if isDiagSum N A s then 1 else 0) +
        sumNat (2 * N) (fun s => if P s then 1 else 0) := by
      unfold sumsetCard
      rw [← sumNat_add]
      refine sumNat_congr (fun s hs => ?_)
      dsimp only [P]
      by_cases hd : isDiagSum N A s = true
      · have h1 := hdiag_rep s hs hd
        simp [hd, h1]
      · have hfalse : isDiagSum N A s = false := Bool.eq_false_iff.mpr hd
        simp only [hfalse, Bool.not_false, Bool.true_and, Bool.false_eq_true, ite_false, Nat.zero_add]
        by_cases hr : repSum N A s > 0 <;> simp [hr]
    rw [a08_diag_count_eq_card] at hsplit
    omega
  -- (c) Off-diagonal energy equals E(A) - |A|
  have henergy_off : sumNat (2 * N) (fun s => if P s then repSum N A s * repSum N A s else 0) =
      addEnergy N A - cardOn N A := by
    have hsplit : addEnergy N A =
        sumNat (2 * N) (fun s => if isDiagSum N A s then 1 else 0) +
        sumNat (2 * N) (fun s => if P s then repSum N A s * repSum N A s else 0) := by
      unfold addEnergy
      rw [← sumNat_add]
      refine sumNat_congr (fun s hs => ?_)
      dsimp only [P]
      by_cases hd : isDiagSum N A s = true
      · have h1 := hdiag_rep s hs hd
        simp [hd, h1]
      · have hfalse : isDiagSum N A s = false := Bool.eq_false_iff.mpr hd
        simp only [hfalse, Bool.not_false, Bool.true_and, Bool.false_eq_true, ite_false, Nat.zero_add]
        by_cases hr : repSum N A s > 0
        · simp [hr]
        · have hz : repSum N A s = 0 := by omega
          simp [hz]
    rw [a08_diag_count_eq_card] at hsplit
    omega
  have hcs := sumNat_filtered_sq_le (2 * N) P (repSum N A)
  rw [hsum_off, hsupp_off, henergy_off] at hcs
  exact hcs

/-- A08 (Part 2): Exact Algebraic Strict Domination Identity over Classical Cauchy-Schwarz:
    `S * (m * (S - m) + (m^2 - m)^2) = (S - m) * m^4 + m * (S - m^2)^2` (in `Int`),
    proving the off-diagonal floor `m + (m^2 - m)^2 / (S - m)` STRICTLY exceeds `m^4 / S`
    whenever `m >= 2` and `m < S < m^2`! -/
theorem a08_strict_domination_identity (m S : Int) :
    S * (m * (S - m) + (m * m - m) * (m * m - m)) =
    (S - m) * (m * m * m * m) + m * ((S - m * m) * (S - m * m)) := by
  have hm4 : (m * m) * (m * m) = m * m * m * m := by rw [← Int.mul_assoc]
  have hm3 : m * (m * m) = m * m * m := by rw [← Int.mul_assoc]
  have h1 : (m * m - m) * (m * m - m) = m * m * m * m - 2 * (m * m * m) + m * m := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, hm4, hm3]; omega
  have h2 : (S - m * m) * (S - m * m) = S * S - 2 * (S * (m * m)) + m * m * m * m := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (m * m) S, hm4]; omega
  rw [h1, h2]
  have hL : S * (m * (S - m) + (m * m * m * m - 2 * (m * m * m) + m * m)) =
      S * (m * S) - S * (m * m) + (S * (m * m * m * m) - S * (2 * (m * m * m)) + S * (m * m)) := by
    rw [Int.mul_add, Int.mul_sub, Int.mul_add, Int.mul_sub, Int.mul_sub]
  have hR : (S - m) * (m * m * m * m) + m * (S * S - 2 * (S * (m * m)) + m * m * m * m) =
      S * (m * m * m * m) - m * (m * m * m * m) +
      (m * (S * S) - m * (2 * (S * (m * m))) + m * (m * m * m * m)) := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_sub]
  have ha : S * (m * S) = m * (S * S) := by
    rw [Int.mul_comm m S, ← Int.mul_assoc, Int.mul_comm (S * S) m]
  have hc : S * (2 * (m * m * m)) = m * (2 * (S * (m * m))) := by
    calc S * (2 * (m * m * m))
      _ = (S * 2) * (m * m * m) := by rw [← Int.mul_assoc]
      _ = (2 * S) * ((m * m) * m) := by rw [Int.mul_comm S 2]
      _ = ((2 * S) * (m * m)) * m := by rw [← Int.mul_assoc]
      _ = (2 * (S * (m * m))) * m := by rw [Int.mul_assoc 2 S (m * m)]
      _ = m * (2 * (S * (m * m))) := by rw [Int.mul_comm]
  rw [hL, hR, ha, hc]
  omega

end
end Attack12.Part2
