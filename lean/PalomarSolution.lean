module

import Solution

@[expose] public section

/-!
# Palomar Solution Surface — Campaign 15: Strategic Attack on Erdős Problem #142 (A01–A12)

Zero-`sorry`, zero-`Classical.choice` (`[propext, Quot.sound]`) proofs discharging all five
flagship theorems specified in `PalomarChallenge.lean`.
-/

namespace Attack12.Palomar

def sumNat : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, f => sumNat n f + f n

def sumInt : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumInt n f + f n

def sumPow (q T : Nat) : Nat :=
  sumNat T (fun t => (t + 1) ^ q)

def sumGeomPow (q m : Nat) : Nat :=
  sumNat m (fun j => (2 ^ j) ^ q)

def gowersU2Z (N : Nat) (f : Nat → Int) : Int :=
  sumInt N (fun h =>
    let s := sumInt N (fun x => f x * f ((x + h) % N))
    s * s)

def gowersU3Z (N : Nat) (f : Nat → Int) : Int :=
  sumInt N (fun h1 =>
    gowersU2Z N (fun x => f x * f ((x + h1) % N)))

def sum4AP (N : Nat) (f0 f1 f2 f3 : Nat → Int) : Int :=
  sumInt N (fun x => sumInt N (fun d =>
    f0 x * f1 ((x + d) % N) * f2 ((x + 2 * d) % N) * f3 ((x + 3 * d) % N)))

def sumLin (n : Nat) (x : Nat → Nat) : Nat := sumNat n x
def sumSq (n : Nat) (x : Nat → Nat) : Nat := sumNat n (fun i => x i * x i)

def evalBase (B : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n + 1, x => x 0 + B * evalBase B n (fun i => x (i + 1))

private theorem sumNat_eq (n : Nat) (f : Nat → Nat) :
    sumNat n f = Attack12.sumNat n f := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumNat, Attack12.sumNat, ih]

private theorem sumInt_eq (n : Nat) (f : Nat → Int) :
    sumInt n f = Attack12.sumInt n f := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumInt, Attack12.sumInt, ih]

private theorem evalBase_eq (B n : Nat) (x : Nat → Nat) :
    evalBase B n x = Attack12.Part2.evalBase B n x := by
  induction n generalizing x with
  | zero => rfl
  | succ k ih => simp only [evalBase, Attack12.Part2.evalBase, ih]

private theorem sumPow_eq (q T : Nat) : sumPow q T = Attack12.Part1.sumPow q T :=
  sumNat_eq T _

private theorem sumGeomPow_eq (q m : Nat) : sumGeomPow q m = Attack12.Part1.sumGeomPow q m :=
  sumNat_eq m _

private theorem gowersU2Z_eq (N : Nat) (f : Nat → Int) :
    gowersU2Z N f = Attack12.gowersU2Z N f := by
  unfold gowersU2Z Attack12.gowersU2Z
  rw [sumInt_eq]
  have hfn : (fun h =>
      let s := sumInt N (fun x => f x * f ((x + h) % N))
      s * s) = (fun h =>
      let s := Attack12.sumInt N (fun x => f x * f ((x + h) % N))
      s * s) := funext fun h => by dsimp only; rw [sumInt_eq]
  rw [hfn]

private theorem gowersU3Z_eq (N : Nat) (f : Nat → Int) :
    gowersU3Z N f = Attack12.gowersU3Z N f := by
  unfold gowersU3Z Attack12.gowersU3Z
  rw [sumInt_eq]
  have hfn : (fun h1 => gowersU2Z N (fun x => f x * f ((x + h1) % N))) =
      (fun h1 => Attack12.gowersU2Z N (fun x => f x * f ((x + h1) % N))) :=
    funext fun h1 => gowersU2Z_eq N _
  rw [hfn]

private theorem sum4AP_eq (N : Nat) (f0 f1 f2 f3 : Nat → Int) :
    sum4AP N f0 f1 f2 f3 = Attack12.Part1.sum4AP N f0 f1 f2 f3 := by
  unfold sum4AP Attack12.Part1.sum4AP
  rw [sumInt_eq]
  have hfn : (fun x => sumInt N (fun d => f0 x * f1 ((x + d) % N) * f2 ((x + 2 * d) % N) * f3 ((x + 3 * d) % N))) =
      (fun x => Attack12.sumInt N (fun d => f0 x * f1 ((x + d) % N) * f2 ((x + 2 * d) % N) * f3 ((x + 3 * d) % N))) :=
    funext fun x => sumInt_eq N _
  rw [hfn]

theorem a01_faulhaber_wall_and_geometric_escape :
    (∀ q T : Nat, T ^ (q + 1) ≤ (q + 1) * sumPow q T) ∧
    (∀ q m : Nat, (2 ^ q - 1) * sumGeomPow q m + 1 = (2 ^ m) ^ q) ∧
    (∀ q m : Nat, (2 ^ q - 1) * sumGeomPow q m < (2 ^ m) ^ q) := by
  have ⟨h1, h2, h3⟩ := Solution.A01
  exact ⟨fun q T => by rw [sumPow_eq]; exact h1 q T,
         fun q m => by rw [sumGeomPow_eq]; exact h2 q m,
         fun q m => by rw [sumGeomPow_eq]; exact h3 q m⟩

theorem a03_exact_constant1_4ap_generalized_von_neumann :
    ∀ N : Nat, 1 < N → Nat.gcd 2 N = 1 → Nat.gcd 3 N = 1 →
    ∀ M : Int, ∀ f0 f1 f2 f3 : Nat → Int,
      (∀ x, x < N → f1 x * f1 x ≤ M * M) →
      (∀ x, x < N → f2 x * f2 x ≤ M * M) →
      (∀ x, x < N → f3 x * f3 x ≤ M * M) →
      (sum4AP N f0 f1 f2 f3) ^ 8 ≤ (N : Int) ^ 12 * M ^ 24 * gowersU3Z N f0 := by
  intro N hN h2 h3 M f0 f1 f2 f3 hf1 hf2 hf3
  rw [sum4AP_eq, gowersU3Z_eq]
  exact Solution.A03 N hN h2 h3 M f0 f1 f2 f3 hf1 hf2 hf3

theorem a05_double_invariant_sphere_hyperplane_compression :
    (∀ n : Nat, ∀ x : Nat → Nat, sumSq n x % 2 = sumLin n x % 2) ∧
    (∀ n : Nat, ∀ x : Nat → Nat, sumLin n x * sumLin n x ≤ n * sumSq n x) ∧
    (∀ n d : Nat, ∀ x : Nat → Nat, (∀ i, i < n → x i < d) → sumSq n x ≤ (d - 1) * sumLin n x) ∧
    (∀ n d L : Nat, 1 ≤ d → ∀ x y z : Nat → Nat,
      (∀ i, i < n → x i < d) → (∀ i, i < n → y i < d) → (∀ i, i < n → z i < d) →
      sumSq n x = L → sumSq n y = L → sumSq n z = L →
      evalBase (2 * d - 1) n x + evalBase (2 * d - 1) n z = 2 * evalBase (2 * d - 1) n y →
      ∀ i, i < n → x i = z i) := by
  have ⟨h1, h2, h3, h4⟩ := Solution.A05
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n x; unfold sumSq sumLin; rw [sumNat_eq, sumNat_eq]; exact h1 n x
  · intro n x; unfold sumSq sumLin; rw [sumNat_eq, sumNat_eq]; exact h2 n x
  · intro n d x hx; unfold sumSq sumLin; rw [sumNat_eq, sumNat_eq]; exact h3 n d x hx
  · intro n d L hd x y z hx hy hz hsx hsy hsz hev i hi
    unfold sumSq at hsx hsy hsz
    rw [sumNat_eq] at hsx hsy hsz
    rw [evalBase_eq, evalBase_eq, evalBase_eq] at hev
    exact h4 n d L hd x y z hx hy hz hsx hsy hsz hev i hi

theorem a07_all_k_level2_lasserre_barrier :
    ∀ k N : Nat, 3 ≤ k → ∀ c0 : Int, ∀ c : Nat → Int,
      1 + k * (k - 2) = (k - 1) * (k - 1) ∧
      (let k1 : Int := ((k - 1 : Nat) : Int)
       let k2 : Int := ((k - 2 : Nat) : Int)
       let S : Int := sumInt N c
       let Q : Int := sumInt N (fun i => c i * c i)
       let momentQuad : Int :=
         (k1 * k1) * (c0 * c0) + 2 * (k1 * k2) * (c0 * S) +
         (k2 * k2) * (S * S) + k2 * Q
       momentQuad = (k1 * c0 + k2 * S) * (k1 * c0 + k2 * S) + k2 * Q ∧
       0 ≤ momentQuad) := by
  intro k N hk c0 c
  have ⟨h1, _, _, h4⟩ := Solution.A07 k N hk c0 c
  refine ⟨h1, ?_⟩
  dsimp only
  rw [sumInt_eq, sumInt_eq]
  exact h4

theorem a10_base_p_carry_destruction_and_freiman_loss :
    ∀ p n : Nat, 3 ≤ p →
      ((p - 1) + (p + 1) = 2 * p) ∧
      (((p - 1) / p + (p + 1) / p) % p ≠ (2 * (p / p)) % p) ∧
      (∀ a b : Nat, a < (p + 1) / 2 → b < (p + 1) / 2 → a + b < p) ∧
      (3 ^ n * ((p + 1) / 2) ^ n ≤ 2 ^ n * p ^ n) :=
  Solution.A10

end Attack12.Palomar
