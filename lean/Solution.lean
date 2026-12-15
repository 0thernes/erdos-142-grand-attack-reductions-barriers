module

public import Challenge

/-!
# Solution — Zero-Mathlib, Zero-Classical.choice Machine-Checked Proofs for A01–A12

Author: Alexander Stephen Donahue (ORCID 0009-0006-8168-9648)
Affiliation: Independent Researcher, Spokane, WA, USA

Proves `Challenge.A01_Spec` through `Challenge.A12_Spec` strictly inside `[propext, Quot.sound]`.
-/

namespace Solution

@[expose] public section

open Attack12
open Attack12.Part1
open Attack12.Part2
open Attack12.Part3
open Challenge

theorem A01 : A01_Spec :=
  ⟨a01_constant_boost_faulhaber_wall,
   a01_power_law_geometric_escape,
   a01_power_law_strict_ceiling⟩

theorem A02 : A02_Spec :=
  ⟨fun N f => ⟨a02_gowers_U2_nonneg N f, a02_gowers_U3_nonneg N f⟩,
   a02_gowers_U2_le_U3,
   a02_bent_quadratic_all_n_separation⟩

theorem A03 : A03_Spec :=
  fun _ hN hodd hcop3 M f0 f1 f2 f3 hf1 hf2 hf3 =>
    a03_generalized_von_neumann_4ap hN hodd hcop3 M f0 f1 f2 f3 hf1 hf2 hf3

theorem A04 : A04_Spec :=
  ⟨a04_telescoping_common_denom,
   a04_dyadic_abel_convergence_bridge,
   a04_harmonic_divergence_sharpness⟩

theorem A05 : A05_Spec :=
  ⟨a05_parity_lock,
   a05_orthogonal_projection_floor,
   a05_linear_shell_ceiling,
   fun _ _ _ hd _ _ _ hx hy hz hsx hsy hsz hap =>
     a05_sphere_hyperplane_3ap_free hd hx hy hz hsx hsy hsz hap⟩

theorem A06 : A06_Spec :=
  ⟨fun _ _ _ _ A inEdge lam hcov hfree =>
     a06_game_minimax_lp_ceiling A inEdge lam hcov hfree,
   a06_cyclic_kap_vertex_regularity,
   a06_exact_cyclic_r3_5_eq_2⟩

theorem A07 : A07_Spec :=
  a07_lasserre2_universal_barrier

theorem A08 : A08_Spec :=
  ⟨fun _ _ hfree => a08_sharpened_3ap_free_energy_floor hfree,
   a08_strict_domination_identity⟩

theorem A09 : A09_Spec :=
  a09_ruzsa_szemeredi_trl_conflict

theorem A10 : A10_Spec :=
  a10_polynomial_carry_and_freiman_loss

theorem A11 : A11_Spec :=
  a11_hypergraph_container_duality

theorem A12 : A12_Spec :=
  ⟨A01, A02, A03, A04, A05, A06, A07, A08, A09, A10, A11⟩

end
end Solution
