/- Copyright 2026 Vasily Psykovsky. Released under the Apache License, Version 2.0. -/

import PinnedStress

open scoped BigOperators

#print axioms PinnedStress.exists_detecting_vector
#print axioms PinnedStress.pointwise_energy_iff_uniform_zero_support

private def testRows (i : Bool) : ℝ →ₗ[ℝ] ℝ :=
  if i then LinearMap.id else 0

/-- A coordinate with nonzero observation cannot carry positive weight. -/
example : ∃ w : Bool → ℝ, w false = 1 ∧ (∀ i, 0 ≤ w i) ∧ w true = 0 := by
  let _ : Infinite ℝ := Infinite.of_injective (fun n : ℕ => (n : ℝ)) Nat.cast_injective
  have pointwise (v : ℝ) :
      ∃ w : Bool → ℝ, w false = 1 ∧ (∀ i, 0 ≤ w i) ∧
        (∑ i, w i * (testRows i v)^2) ≤ 0 := by
    refine ⟨fun i => if i then 0 else 1, rfl, ?_, le_of_eq ?_⟩
    · intro i
      cases i <;> simp
    · apply Finset.sum_eq_zero
      intro i _
      cases i <;> simp [testRows]
  obtain ⟨w, hw, hnonneg, support⟩ :=
    (PinnedStress.pointwise_energy_iff_uniform_zero_support
      testRows (fun x => x^2) (fun x => sq_nonneg x) (fun x => by simp)
      (fun weight => weight false = 1)).mp pointwise
  refine ⟨w, hw, hnonneg, ?_⟩
  by_contra h
  have badMap := support true (lt_of_le_of_ne (hnonneg true) (Ne.symm h))
  have badValue := congrArg (fun g : ℝ →ₗ[ℝ] ℝ => g 1) badMap
  simp [testRows] at badValue

/-- A sole nonzero row with weight fixed to one cannot pass the pointwise test. -/
example : ¬ (∀ v : ℝ, ∃ w : Unit → ℝ, w () = 1 ∧ (∀ i, 0 ≤ w i) ∧
    (∑ i, w i * v^2) ≤ 0) := by
  intro h
  obtain ⟨w, hw, _, hi⟩ := h 1
  have bad : (1 : ℝ) ≤ 0 := by simpa [hw] using hi
  exact (not_le_of_gt zero_lt_one) bad


section StatementChecks

variable {K V W ι : Type*} [Field K] [Infinite K]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [Fintype ι]

example (f : ι → V →ₗ[K] W) :
    ∃ v, ∀ i, f i v = 0 ↔ f i = 0 :=
  PinnedStress.exists_detecting_vector f

example (f : ι → V →ₗ[K] W) (energy : W → ℝ)
    (energy_nonneg : ∀ x, 0 ≤ energy x)
    (energy_zero : ∀ x, energy x = 0 ↔ x = 0)
    (admissible : (ι → ℝ) → Prop) :
    (∀ v, ∃ w : ι → ℝ, admissible w ∧ (∀ i, 0 ≤ w i) ∧
      (∑ i, w i * energy (f i v)) ≤ 0) ↔
    ∃ w : ι → ℝ, admissible w ∧ (∀ i, 0 ≤ w i) ∧ ∀ i, 0 < w i → f i = 0 :=
  PinnedStress.pointwise_energy_iff_uniform_zero_support f energy energy_nonneg energy_zero admissible

end StatementChecks
