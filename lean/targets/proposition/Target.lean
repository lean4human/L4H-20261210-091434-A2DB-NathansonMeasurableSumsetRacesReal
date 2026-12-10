import Mathlib

open MeasureTheory
open scoped Pointwise

/-- A natural multiple of a set is its iterated Minkowski sum. -/
def wishpool_target_prop : Prop :=
  ∀ (n H : ℕ), 2 ≤ n → 2 ≤ H →
    ∀ θ : Fin (n - 1) → Fin H → ℝ,
      ∃ A : Fin n → Set ℝ,
        (∀ (i : Fin n) (k : Fin H),
          NullMeasurableSet ((k.val + 1) • A i) volume ∧
            volume ((k.val + 1) • A i) ≠ ⊤) ∧
        ∀ (i : Fin (n - 1)) (k : Fin H),
          volume.real ((k.val + 1) • A ⟨i.val, by
            have hi := i.isLt
            omega⟩) -
            volume.real ((k.val + 1) • A ⟨i.val + 1, by
              have hi := i.isLt
              omega⟩) = θ i k
