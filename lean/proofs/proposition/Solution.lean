-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.Arith.Additive.NathansonMeasurableSumsetRaces

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro n H hn hH θ
  obtain ⟨A, _, hMeasure, hDifference, _⟩ :=
    D5.S3.Arith.Additive.NathansonMeasurableSumsetRaces.nathanson_problem_two_real
      n H hn hH θ
  refine ⟨A, ?_, hDifference⟩
  intro i k
  obtain ⟨hMeasurable, hFinite⟩ := hMeasure i (k.val + 1)
  exact ⟨hMeasurable.nullMeasurableSet, hFinite⟩
