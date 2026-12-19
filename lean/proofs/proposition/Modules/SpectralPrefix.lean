import FrozenSpectralData
import KyFanCapacity

open Matrix Unitary
open scoped Matrix BigOperators ComplexOrder MatrixOrder

namespace SeparableKyFan

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable abbrev eigenIndex (ι : Type*) [Fintype ι] :
    Fin (Fintype.card ι) ≃ ι := Fintype.equivOfCardEq (Fintype.card_fin _)

noncomputable def diagonalPrefix (ι : Type*) [Fintype ι] [DecidableEq ι] (k : ℕ) :
    Matrix ι ι ℂ :=
  Matrix.diagonal fun i => if ((eigenIndex ι).symm i).val < k then 1 else 0

noncomputable def spectralPrefix {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (k : ℕ) :
    Matrix ι ι ℂ :=
  conjStarAlgAut ℂ _ hA.eigenvectorUnitary (diagonalPrefix ι k)

theorem spectralPrefix_hermitian {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (k : ℕ) :
    (spectralPrefix hA k).IsHermitian := by
  change star (conjStarAlgAut ℂ _ hA.eigenvectorUnitary (diagonalPrefix ι k)) =
    conjStarAlgAut ℂ _ hA.eigenvectorUnitary (diagonalPrefix ι k)
  rw [← map_star]
  congr 1
  ext i j
  by_cases h : i = j
  · subst j
    by_cases hk : ((eigenIndex ι).symm i).val < k <;> simp [diagonalPrefix, Matrix.star_apply, hk]
  · simp [diagonalPrefix, Matrix.star_apply, h, Ne.symm h]

theorem spectralPrefix_idem {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (k : ℕ) :
    spectralPrefix hA k * spectralPrefix hA k = spectralPrefix hA k := by
  unfold spectralPrefix
  rw [← map_mul]
  congr 1
  rw [diagonalPrefix, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  split <;> simp_all

omit [DecidableEq ι] in
theorem posSemidef_of_hermitian_idem (P : Matrix ι ι ℂ) (h : P.IsHermitian) (hP : P * P = P) :
    P.PosSemidef := by
  have hh := Matrix.posSemidef_conjTranspose_mul_self P
  simpa only [h.eq, hP] using hh

theorem spectralPrefix_positive {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (k : ℕ) :
    (spectralPrefix hA k).PosSemidef :=
  posSemidef_of_hermitian_idem _ (spectralPrefix_hermitian hA k) (spectralPrefix_idem hA k)

theorem spectralPrefix_le_one {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (k : ℕ) :
    spectralPrefix hA k ≤ 1 := by
  let P := spectralPrefix hA k
  have hP : P.IsHermitian := spectralPrefix_hermitian hA k
  have hPP : P * P = P := spectralPrefix_idem hA k
  apply Matrix.le_iff.mpr
  apply posSemidef_of_hermitian_idem
  · exact Matrix.isHermitian_one.sub hP
  · change (1 - P) * (1 - P) = 1 - P
    simp [mul_sub, sub_mul, hPP]

private theorem trace_conj (U : unitary (Matrix ι ι ℂ)) (X : Matrix ι ι ℂ) :
    (conjStarAlgAut ℂ _ U X).trace = X.trace := by
  rw [conjStarAlgAut_apply, Matrix.trace_mul_comm, ← mul_assoc,
    Unitary.coe_star_mul_self, one_mul]

theorem spectralPrefix_trace_mul {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (k : ℕ) :
    (spectralPrefix hA k * A).trace =
      (∑ p : Fin (Fintype.card ι), if p.val < k then (hA.eigenvalues₀ p : ℂ) else 0) := by
  calc
    (spectralPrefix hA k * A).trace =
      (conjStarAlgAut ℂ _ hA.eigenvectorUnitary (diagonalPrefix ι k) *
        conjStarAlgAut ℂ _ hA.eigenvectorUnitary
          (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues))).trace := by
            rw [← hA.spectral_theorem]
            rfl
    _ = (diagonalPrefix ι k * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)).trace := by
          rw [← map_mul, trace_conj]
    _ = _ := by
        simp only [diagonalPrefix, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
          Function.comp_apply, Matrix.IsHermitian.eigenvalues]
        apply Fintype.sum_equiv (eigenIndex ι).symm
        intro i
        split <;> simp_all

end SeparableKyFan
