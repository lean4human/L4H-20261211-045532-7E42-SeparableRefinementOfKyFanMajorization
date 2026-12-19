import Mathlib

open scoped BigOperators

namespace SeparableKyFan

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma squaredEntries_mem_doublyStochastic (U : unitary (Matrix ι ι ℂ)) :
    (fun i j => Complex.normSq ((U : Matrix ι ι ℂ) i j) : Matrix ι ι ℝ) ∈
      doublyStochastic ℝ ι := by
  refine mem_doublyStochastic_iff_sum.mpr ⟨fun _ _ => Complex.normSq_nonneg _, ?_, ?_⟩
  · intro i
    have h := congrArg (fun M : Matrix ι ι ℂ => (M i i).re) (Unitary.coe_mul_star_self U)
    simp only [Unitary.coe_star] at h
    simpa only [Matrix.mul_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj, Complex.re_sum,
      Complex.ofReal_re, Matrix.one_apply_eq, Complex.one_re] using h
  · intro j
    have h := congrArg (fun M : Matrix ι ι ℂ => (M j j).re) (Unitary.coe_star_mul_self U)
    simpa only [Matrix.mul_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, Complex.star_def, mul_comm (starRingEnd ℂ _),
      Complex.mul_conj, Complex.re_sum, Complex.ofReal_re, Matrix.one_apply_eq,
      Complex.one_re] using h

private lemma rearrange_doublyStochastic (a b : ι → ℝ) (hab : Monovary a b)
    (W : Matrix ι ι ℝ) (hW : W ∈ doublyStochastic ℝ ι) :
    (∑ i, ∑ j, a i * b j * W i j) ≤ ∑ i, a i * b i := by
  obtain ⟨w, hw, hwsum, hW⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hW
  calc
    (∑ i, ∑ j, a i * b j * W i j) =
        ∑ i, ∑ j, ∑ σ, a i * b j * (w σ * σ.permMatrix ℝ i j) := by
      rw [← hW]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    _ = ∑ i, ∑ σ, ∑ j, a i * b j * (w σ * σ.permMatrix ℝ i j) := by
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ σ, ∑ i, ∑ j, a i * b j * (w σ * σ.permMatrix ℝ i j) := Finset.sum_comm
    _ = ∑ σ, w σ * ∑ i, a i * b (σ i) := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single (σ i)]
      · simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, mul_comm]
      · intro j _ hji
        simp [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Ne.symm hji]
      · simp
    _ ≤ ∑ σ, w σ * ∑ i, a i * b i :=
      Finset.sum_le_sum fun σ _ =>
        mul_le_mul_of_nonneg_left (hab.sum_mul_comp_perm_le_sum_mul (σ := σ)) (hw σ)
    _ = _ := by rw [← Finset.sum_mul, hwsum, one_mul]

private lemma trace_diagonal_unitary_diagonal (a b : ι → ℝ)
    (U : unitary (Matrix ι ι ℂ)) :
    (Matrix.diagonal (fun i => (a i : ℂ)) * (U : Matrix ι ι ℂ) *
      Matrix.diagonal (fun j => (b j : ℂ)) * (star U : Matrix ι ι ℂ)).trace.re =
      ∑ i, ∑ j, a i * b j * Complex.normSq ((U : Matrix ι ι ℂ) i j) := by
  simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Complex.star_def]
  calc
    (((a i : ℂ) * (U : Matrix ι ι ℂ) i j * (b j : ℂ)) *
          starRingEnd ℂ ((U : Matrix ι ι ℂ) i j)).re =
        ((a i : ℂ) * (b j : ℂ) *
          (((U : Matrix ι ι ℂ) i j) * starRingEnd ℂ ((U : Matrix ι ι ℂ) i j))).re := by
      congr 1
      ac_rfl
    _ = _ := by rw [Complex.mul_conj, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- The real part of the trace of a product of Hermitian matrices is bounded by the
dot product of their eigenvalues in decreasing order. -/
theorem trace_mul_re_le_sum_sorted_spectra {A B : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A * B).trace.re ≤ ∑ i, hA.eigenvalues₀ i * hB.eigenvalues₀ i := by
  let UA := hA.eigenvectorUnitary
  let UB := hB.eigenvectorUnitary
  let U := star UA * UB
  let da := Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))
  let db := Matrix.diagonal (fun j => (hB.eigenvalues j : ℂ))
  have hAs : A = (UA : Matrix ι ι ℂ) * da * (star UA : Matrix ι ι ℂ) := by
    simpa only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_eq_complex_ofReal, Function.comp_def]
      using hA.spectral_theorem
  have hBs : B = (UB : Matrix ι ι ℂ) * db * (star UB : Matrix ι ι ℂ) := by
    simpa only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_eq_complex_ofReal, Function.comp_def]
      using hB.spectral_theorem
  have htrace : (A * B).trace =
      (da * (U : Matrix ι ι ℂ) * db * (star U : Matrix ι ι ℂ)).trace := by
    rw [hAs, hBs]
    simp only [U, Submonoid.coe_mul, Unitary.coe_star, star_mul, star_star, mul_assoc]
    rw [Matrix.trace_mul_comm (UA : Matrix ι ι ℂ)]
    simp only [mul_assoc]
  rw [htrace, trace_diagonal_unitary_diagonal]
  have hmono : Monovary hA.eigenvalues hB.eigenvalues :=
    (hA.eigenvalues₀_antitone.monovary hB.eigenvalues₀_antitone).comp_right
      (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
  exact (rearrange_doublyStochastic _ _ hmono _ (squaredEntries_mem_doublyStochastic U)).trans_eq
    ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm.sum_comp
      (fun i => hA.eigenvalues₀ i * hB.eigenvalues₀ i))

end SeparableKyFan
