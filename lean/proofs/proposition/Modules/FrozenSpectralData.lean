import SortedSpectrumNormalization

open Matrix Polynomial
open scoped Matrix BigOperators Kronecker ComplexOrder

namespace SeparableKyFan

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem trace_eq_of_charpoly_eq (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ)
    (h : A.charpoly = B.charpoly) : A.trace = B.trace := by
  rw [Matrix.trace_eq_sum_roots_charpoly, Matrix.trace_eq_sum_roots_charpoly, h]

theorem trace_eq_of_real_diagonal_charpoly {d : ℕ} (A : Matrix ι ι ℂ)
    (s : Fin d → ℝ)
    (h : A.charpoly = (Matrix.diagonal fun i => (s i : ℂ)).charpoly) :
    A.trace = ((∑ i, s i : ℝ) : ℂ) := by
  rw [trace_eq_of_charpoly_eq A _ h, Matrix.trace_diagonal]
  exact (Complex.ofReal_sum _ _).symm

theorem posSemidef_of_sorted_charpoly (A : Matrix ι ι ℂ) (hA : A.IsHermitian)
    {d : ℕ} (hc : Fintype.card ι = d) (s : Fin d → ℝ) (hs : Antitone s)
    (hs₀ : ∀ i, 0 ≤ s i)
    (h : A.charpoly = (Matrix.diagonal fun i => (s i : ℂ)).charpoly) :
    A.PosSemidef := by
  have he := eigenvalues₀_eq_cast_of_sorted_charpoly A hA hc s hs h
  apply hA.posSemidef_iff_eigenvalues_nonneg.mpr
  intro i
  rw [Matrix.IsHermitian.eigenvalues, he]
  exact hs₀ _

theorem aligned_trace
    {m n : ℕ} (A0 A1 : Matrix (Fin m) (Fin m) ℂ)
    (B0 B1 : Matrix (Fin n) (Fin n) ℂ)
    (a0 a1 : Fin m → ℝ) (b0 b1 : Fin n → ℝ)
    (hA0 : A0.charpoly = (Matrix.diagonal fun i => (a0 i : ℂ)).charpoly)
    (hA1 : A1.charpoly = (Matrix.diagonal fun i => (a1 i : ℂ)).charpoly)
    (hB0 : B0.charpoly = (Matrix.diagonal fun i => (b0 i : ℂ)).charpoly)
    (hB1 : B1.charpoly = (Matrix.diagonal fun i => (b1 i : ℂ)).charpoly) :
    (A0 ⊗ₖ B0 + A1 ⊗ₖ B1).trace =
      (Matrix.diagonal fun i : Fin m × Fin n =>
        ((a0 i.1 * b0 i.2 + a1 i.1 * b1 i.2 : ℝ) : ℂ)).trace := by
  rw [Matrix.trace_add, Matrix.trace_kronecker, Matrix.trace_kronecker,
    trace_eq_of_real_diagonal_charpoly A0 _ hA0,
    trace_eq_of_real_diagonal_charpoly A1 _ hA1,
    trace_eq_of_real_diagonal_charpoly B0 _ hB0,
    trace_eq_of_real_diagonal_charpoly B1 _ hB1, Matrix.trace_diagonal]
  simp only [Fintype.sum_prod_type, Complex.ofReal_sum, Complex.ofReal_add, Complex.ofReal_mul,
    Finset.sum_add_distrib]
  simp only [Finset.sum_mul, Finset.mul_sum]
  congr 1 <;> apply Finset.sum_comm

end SeparableKyFan
