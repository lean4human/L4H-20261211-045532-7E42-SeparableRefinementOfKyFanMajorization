import ProjectedTraceBound
import SpectralPrefix

open Matrix
open scoped Matrix BigOperators Kronecker ComplexOrder MatrixOrder

namespace SeparableKyFan

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem eigenvalues₀_nonnegative {A : Matrix ι ι ℂ} (hA : A.PosSemidef)
    (i : Fin (Fintype.card ι)) : 0 ≤ hA.isHermitian.eigenvalues₀ i := by
  have h := hA.eigenvalues_nonneg (eigenIndex ι i)
  simpa [Matrix.IsHermitian.eigenvalues] using h

theorem trace_re_eq_sum_eigenvalues₀ {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    A.trace.re = ∑ i, hA.eigenvalues₀ i := by
  rw [hA.trace_eq_sum_eigenvalues]
  simp only [Complex.re_sum, Matrix.IsHermitian.eigenvalues]
  exact Fintype.sum_equiv (eigenIndex ι).symm _ _ fun _ => rfl

noncomputable def partialSpectrum {m n : ℕ}
    {E : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ} (hE : 0 ≤ E) : Fin n → ℝ :=
  fun j => (partialTraceLeft_posSemidef (Matrix.nonneg_iff_posSemidef.mp hE)).isHermitian.eigenvalues₀
    (Fin.cast (Fintype.card_fin n).symm j)

theorem partialSpectrum_nonneg {m n : ℕ}
    {E : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ} (hE : 0 ≤ E) (j : Fin n) :
    0 ≤ partialSpectrum hE j :=
  eigenvalues₀_nonnegative (partialTraceLeft_posSemidef (Matrix.nonneg_iff_posSemidef.mp hE)) _

theorem partialSpectrum_le_dimension {m n : ℕ}
    {E : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ} (hE : 0 ≤ E) (hEI : E ≤ 1) (j : Fin n) :
    partialSpectrum hE j ≤ (m : ℝ) := by
  have h : (partialTraceLeft (1 - E)).PosSemidef :=
    partialTraceLeft_posSemidef (Matrix.le_iff.mp hEI)
  have hOne :
      partialTraceLeft (1 : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) =
        (m : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
    rw [← Matrix.one_kronecker_one, partialTraceLeft_kronecker, Matrix.trace_one, Fintype.card_fin]
  rw [partialTraceLeft_sub, hOne] at h
  unfold partialSpectrum
  exact eigenvalues₀_le_of_posSemidef_scalar_sub _ (m : ℝ) (by simpa using h) _

theorem sum_partialSpectrum {m n : ℕ}
    {E : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ} (hE : 0 ≤ E) :
    ∑ j, partialSpectrum hE j = E.trace.re := by
  have h := trace_re_eq_sum_eigenvalues₀
    (partialTraceLeft_posSemidef (Matrix.nonneg_iff_posSemidef.mp hE)).isHermitian
  rw [← trace_partialTraceLeft E]
  refine Eq.trans ?_ h.symm
  unfold partialSpectrum
  refine Fintype.sum_equiv (finCongr (Fintype.card_fin n).symm) _ _ ?_
  intro j
  rfl

end SeparableKyFan
