-- trureturing-ref: 5c944556f920f3b2806b458e82866ad0544e7b5b
import Target
import D5.S1.Recurrence.Algebraic.KurkovConvolutionRowRecursion

open D5.S1.Recurrence.Algebraic.KurkovConvolutionRowRecursion

private theorem kurkovA340991_recursion_eq {K : Type*} [CommSemiring K]
    (a : ℕ → K) (n k : ℕ) :
    KurkovA340991.kurkovR a n k = kurkovR a n k := by
  induction n generalizing k with
  | zero => rw [KurkovA340991.kurkovR.eq_1, kurkovR.eq_1]
  | succ n ih =>
      cases n with
      | zero =>
          cases k with
          | zero => rw [KurkovA340991.kurkovR.eq_2, kurkovR.eq_2]
          | succ k => rw [KurkovA340991.kurkovR.eq_3, kurkovR.eq_3]
      | succ n =>
          cases k with
          | zero => rw [KurkovA340991.kurkovR.eq_4, kurkovR.eq_4]
          | succ k => rw [KurkovA340991.kurkovR.eq_5, kurkovR.eq_5, ih, ih]

theorem wishpool_solution : wishpool_target_prop := by
  intro K _ a
  obtain ⟨A, hA, hrow⟩ := result K a
  refine ⟨A, ?_, ?_⟩
  · simpa only [IsSourceSeries, sourceSeries, KurkovA340991.sourceSeries] using hA
  · intro n hn
    simpa only [rowPolynomial, KurkovA340991.rowPolynomial, T, KurkovA340991.T,
      kurkovA340991_recursion_eq] using hrow n hn
