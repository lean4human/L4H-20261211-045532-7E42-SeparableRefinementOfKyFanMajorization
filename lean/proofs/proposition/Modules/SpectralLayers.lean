import SpectralPrefix
import KyFanCapacity

open Matrix Unitary
open scoped BigOperators ComplexOrder MatrixOrder

namespace SeparableKyFan

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : Matrix ι ι ℂ}

/-- The ordered spectrum extended by zero beyond the last index. -/
noncomputable def spectralAtNat (hA : A.IsHermitian) (i : ℕ) : ℝ :=
  if hi : i < Fintype.card ι then hA.eigenvalues₀ ⟨i, hi⟩ else 0

/-- The coefficient of the spectral projection onto the first `i + 1` eigenvectors. -/
noncomputable def spectralGap (hA : A.IsHermitian) (i : ℕ) : ℝ :=
  spectralAtNat hA i - spectralAtNat hA (i + 1)

theorem spectralAtNat_card (hA : A.IsHermitian) :
    spectralAtNat hA (Fintype.card ι) = 0 := by
  simp [spectralAtNat]

theorem spectralGap_nonneg (hA : A.PosSemidef) (i : ℕ) :
    0 ≤ spectralGap hA.isHermitian i := by
  unfold spectralGap spectralAtNat
  by_cases hi' : i + 1 < Fintype.card ι
  · have hi : i < Fintype.card ι := by omega
    rw [dite_eq_left hi, dite_eq_left hi']
    apply sub_nonneg.mpr (hA.isHermitian.eigenvalues₀_antitone _)
    exact Nat.le_succ i
  · rw [dite_eq_right hi']
    split
    · rename_i hi
      simpa [Matrix.IsHermitian.eigenvalues] using
        hA.eigenvalues_nonneg (eigenIndex ι ⟨i, hi⟩)
    · simp

private theorem trace_conj_unitary (U : unitary (Matrix ι ι ℂ)) (X : Matrix ι ι ℂ) :
    (conjStarAlgAut ℂ _ U X).trace = X.trace := by
  rw [conjStarAlgAut_apply, Matrix.trace_mul_comm, ← mul_assoc,
    Unitary.coe_star_mul_self, one_mul]

private theorem diagonalPrefix_trace (k : ℕ) (hk : k ≤ Fintype.card ι) :
    (diagonalPrefix ι k).trace = (k : ℂ) := by
  rw [diagonalPrefix, Matrix.trace_diagonal]
  calc
    (∑ i : ι, if ((eigenIndex ι).symm i).val < k then (1 : ℂ) else 0) =
        ∑ j : Fin (Fintype.card ι), if j.val < k then (1 : ℂ) else 0 :=
      (eigenIndex ι).symm.sum_comp
        (fun j : Fin (Fintype.card ι) => if j.val < k then (1 : ℂ) else 0)
    _ = _ := by
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [Fin.card_filter_val_lt, min_eq_right hk]

theorem spectralPrefix_trace (hA : A.IsHermitian) (k : ℕ) (hk : k ≤ Fintype.card ι) :
    (spectralPrefix hA k).trace = (k : ℂ) := by
  rw [spectralPrefix, trace_conj_unitary, diagonalPrefix_trace k hk]

private theorem diagonalPrefix_rank (k : ℕ) (hk : k ≤ Fintype.card ι) :
    (diagonalPrefix ι k).rank = k := by
  have traceRank : (diagonalPrefix ι k).trace = ((diagonalPrefix ι k).rank : ℂ) := by
    rw [diagonalPrefix, Matrix.trace_diagonal, Matrix.rank_diagonal, Fintype.card_subtype]
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext i
    by_cases hi : ((eigenIndex ι).symm i).val < k <;> simp [hi]
  exact Nat.cast_inj (R := ℂ).mp (traceRank.symm.trans (diagonalPrefix_trace k hk))

theorem spectralPrefix_rank (hA : A.IsHermitian) (k : ℕ) (hk : k ≤ Fintype.card ι) :
    (spectralPrefix hA k).rank = k := by
  unfold spectralPrefix
  rw [conjStarAlgAut_apply, ← Unitary.coe_star]
  simpa [-isUnit_iff_ne_zero, -Unitary.coe_star] using diagonalPrefix_rank (ι := ι) k hk

private theorem sum_range_gaps_from (a : ℕ → ℝ) (j N : ℕ) (h : j ≤ N) :
    (∑ r ∈ Finset.range N, if j ≤ r then a r - a (r + 1) else 0) = a j - a N := by
  induction N with
  | zero =>
      have hj : j = 0 := by omega
      simp [hj]
  | succ N ih =>
      rw [Finset.sum_range_succ]
      by_cases h' : j ≤ N
      · rw [ih h', ite_eq_left h']
        ring
      · have hj : j = N+1 := by omega
        have hz : (∑ r ∈ Finset.range N, if j ≤ r then a r - a (r + 1) else 0) = 0 := by
          apply Finset.sum_eq_zero
          intro r hr
          have hr' := Finset.mem_range.mp hr
          rw [ite_eq_right (by omega)]
        rw [hz, ite_eq_right h', hj, sub_self, add_zero]

/-- The ordered spectral resolution written as a sum of prefix projections. -/
theorem eq_sum_spectralLayers (hA : A.IsHermitian) :
    A = ∑ r ∈ Finset.range (Fintype.card ι),
      (spectralGap hA r : ℂ) • spectralPrefix hA (r + 1) := by
  conv_lhs => rw [hA.spectral_theorem]
  simp only [spectralPrefix, ← map_smul, ← map_sum]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [diagonalPrefix, Matrix.diagonal_apply_eq, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, Function.comp_apply, Matrix.IsHermitian.eigenvalues]
    let u := (eigenIndex ι).symm i
    change (hA.eigenvalues₀ u : ℂ) = ∑ r ∈ Finset.range (Fintype.card ι),
      (spectralGap hA r : ℂ) * (if u.val < r + 1 then 1 else 0)
    have hsum := sum_range_gaps_from (spectralAtNat hA) u.val (Fintype.card ι) u.isLt.le
    rw [spectralAtNat_card, sub_zero, spectralAtNat, dite_eq_left u.isLt] at hsum
    have hrew (r : ℕ) : (spectralGap hA r : ℂ) * (if u.val < r + 1 then 1 else 0) =
        ((if u.val ≤ r then spectralAtNat hA r - spectralAtNat hA (r + 1) else 0 : ℝ) : ℂ) := by
      by_cases hr : u.val ≤ r
      · rw [ite_eq_left (by omega), ite_eq_left hr, mul_one]
        rfl
      · rw [ite_eq_right (by omega), ite_eq_right hr, mul_zero, Complex.ofReal_zero]
    simp_rw [hrew, ← Complex.ofReal_sum, hsum]
  · simp [diagonalPrefix, hij, Matrix.sum_apply]

end SeparableKyFan
