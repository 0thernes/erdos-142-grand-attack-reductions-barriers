module

public import Solution
public import NonVacuity
public import AdversarialTests

/-!
# VerifyAxioms — Verbatim Axiom Audit for All 12 Strategic Theorems + Witnesses + Adversarial Tests

Permitted axioms: `[propext, Quot.sound]` ONLY (strictly ZERO `Classical.choice`, ZERO `Lean.ofReduceBool`, ZERO `sorryAx`).
-/

#print axioms Solution.A01
#print axioms Solution.A02
#print axioms Solution.A03
#print axioms Solution.A04
#print axioms Solution.A05
#print axioms Solution.A06
#print axioms Solution.A07
#print axioms Solution.A08
#print axioms Solution.A09
#print axioms Solution.A10
#print axioms Solution.A11
#print axioms Solution.A12

#print axioms NonVacuity.nv01_a01_witness
#print axioms NonVacuity.nv02_a02_bent_witness
#print axioms NonVacuity.nv03_a03_gvn4_witness
#print axioms NonVacuity.nv04_a04_abel_harmonic_witness
#print axioms NonVacuity.nv05_a05_sphere_hyperplane_witness
#print axioms NonVacuity.nv06_a06_cyclic_witness
#print axioms NonVacuity.nv07_a07_lasserre2_witness
#print axioms NonVacuity.nv08_a08_stanley4_witness
#print axioms NonVacuity.nv09_a09_rs_witness
#print axioms NonVacuity.nv10_a10_carry_witness
#print axioms NonVacuity.nv11_a11_container_witness
#print axioms NonVacuity.nv12_master_witness

#print axioms AdversarialTests.at01_a01_constant_boost_exceeds_quadratic
#print axioms AdversarialTests.at02_a02_bent_strict_separation
#print axioms AdversarialTests.at03_a03_coprimality_necessary
#print axioms AdversarialTests.at04_a04_harmonic_beats_constant_3
#print axioms AdversarialTests.at05_a06_strict_lp1_integrality_gap
#print axioms AdversarialTests.at06_a07_k2_collapses_barrier_to_zero
#print axioms AdversarialTests.at07_a08_non_3ap_free_breaks_diag_rep
#print axioms AdversarialTests.at08_a08_strict_domination_gap
#print axioms AdversarialTests.at09_a09_even_modulus_breaks_halfMod
#print axioms AdversarialTests.at10_a10_base1_breaks_carry_destruction
