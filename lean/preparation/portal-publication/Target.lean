import Mathlib

open scoped BigOperators

/-- The input sequence as a series with zero coefficient at degree zero. -/
noncomputable def KurkovA340991.sourceSeries {K : Type*} [CommSemiring K]
    (a : ℕ → K) : PowerSeries K :=
  PowerSeries.mk (fun j => if j = 0 then 0 else a j)

/-- The coefficient of degree n in the r-fold convolution. -/
noncomputable def KurkovA340991.T {K : Type*} [CommSemiring K]
    (A : PowerSeries K) (n r : ℕ) : K :=
  PowerSeries.coeff n (A ^ r)

/-- The polynomial whose coefficients are the entries in row n. -/
noncomputable def KurkovA340991.rowPolynomial {K : Type*} [CommSemiring K]
    (A : PowerSeries K) (n : ℕ) : Polynomial K :=
  ∑ r ∈ Finset.range (n + 1), Polynomial.C (KurkovA340991.T A n r) * Polynomial.X ^ r

/-- Kurkov's shifted recurrence, with zero values along the zero indices. -/
noncomputable def KurkovA340991.kurkovR {K : Type*} [CommSemiring K]
    (a : ℕ → K) : ℕ → ℕ → Polynomial K
  | 0, _ => 0
  | 1, 0 => 0
  | 1, k + 1 => Polynomial.C (a (k + 1))
  | _n + 2, 0 => 0
  | n + 2, k + 1 =>
      KurkovA340991.kurkovR a (n + 1) (k + 2) +
        Polynomial.X * Polynomial.C (a (k + 1)) * KurkovA340991.kurkovR a (n + 1) 1
termination_by n _ => n
decreasing_by
  all_goals simp_wf

def wishpool_target_prop : Prop :=
  ∀ (K : Type*) [CommSemiring K] (a : ℕ → K),
    ∃ A : PowerSeries K,
      A = KurkovA340991.sourceSeries a ∧
        ∀ n : ℕ, 1 ≤ n →
          KurkovA340991.rowPolynomial A n = Polynomial.X * KurkovA340991.kurkovR a n 1
