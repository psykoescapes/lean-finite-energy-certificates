/- Copyright 2026 Vasily Psykovsky. Released under the Apache License, Version 2.0. -/

import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic

/-! # A uniform certificate for nonnegative weighted energies

A certificate may initially depend on the test vector. If all energy terms
are nonnegative and each vanishes exactly when its associated linear map
vanishes, one admissible choice of weights works for the entire vector space.
-/

open scoped BigOperators

namespace PinnedStress

/-- Among finitely many linear maps, one vector detects every nonzero map. -/
theorem exists_detecting_vector
    {K V W ι : Type*} [Field K] [Infinite K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [Finite ι]
    (f : ι → V →ₗ[K] W) : ∃ v, ∀ i, f i v = 0 ↔ f i = 0 := by
  classical
  let Active := {i : ι // f i ≠ 0}
  let kernels (i : Active) := (f i.val).ker
  have proper (i : Active) : kernels i ≠ ⊤ := fun h =>
    i.property (LinearMap.ker_eq_top.mp h)
  obtain ⟨v, hv⟩ := Submodule.exists_forall_notMem_of_forall_ne_top kernels proper
  refine ⟨v, fun i => ⟨?_, fun hi => by simp [hi]⟩⟩
  intro h
  by_contra hi
  exact hv ⟨i, hi⟩ (LinearMap.mem_ker.mpr h)

/-- Pointwise feasible nonpositive energy is equivalent to one admissible
nonnegative weight vector supported entirely on the zero linear maps.
The admissibility predicate can encode normalization and equilibrium, and may
also encode the existence of auxiliary dual multipliers. -/
theorem pointwise_energy_iff_uniform_zero_support
    {K V W ι : Type*} [Field K] [Infinite K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [Fintype ι]
    (f : ι → V →ₗ[K] W) (energy : W → ℝ)
    (energy_nonneg : ∀ y, 0 ≤ energy y) (energy_zero : ∀ y, energy y = 0 ↔ y = 0)
    (admissible : (ι → ℝ) → Prop) :
    (∀ v, ∃ w : ι → ℝ, admissible w ∧ (∀ i, 0 ≤ w i) ∧
      (∑ i, w i * energy (f i v)) ≤ 0) ↔
    ∃ w : ι → ℝ, admissible w ∧ (∀ i, 0 ≤ w i) ∧ ∀ i, 0 < w i → f i = 0 := by
  classical
  constructor
  · intro pointwise
    obtain ⟨v, detect⟩ := exists_detecting_vector f
    obtain ⟨w, valid, nonneg, upper⟩ := pointwise v
    have terms (i : ι) : 0 ≤ w i * energy (f i v) :=
      mul_nonneg (nonneg i) (energy_nonneg _)
    have sum_zero : (∑ i, w i * energy (f i v)) = 0 :=
      le_antisymm upper (Finset.sum_nonneg fun i _ => terms i)
    have each_zero :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => terms i).mp sum_zero
    refine ⟨w, valid, nonneg, fun i hi => (detect i).mp ((energy_zero _).mp ?_)⟩
    exact (mul_eq_zero.mp (each_zero i (Finset.mem_univ i))).resolve_left (ne_of_gt hi)
  · rintro ⟨w, valid, nonneg, support⟩ v
    refine ⟨w, valid, nonneg, le_of_eq ?_⟩
    apply Finset.sum_eq_zero
    intro i _
    rcases (nonneg i).eq_or_lt with hi | hi
    · rw [← hi, zero_mul]
    · rw [support i hi, LinearMap.zero_apply, (energy_zero 0).mpr rfl, mul_zero]

end PinnedStress
