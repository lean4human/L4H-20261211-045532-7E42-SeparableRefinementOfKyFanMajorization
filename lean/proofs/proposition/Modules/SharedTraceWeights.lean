import PartialSpectrum
import SpectralLayers

open Matrix
open scoped Matrix BigOperators Kronecker ComplexOrder MatrixOrder

namespace SeparableKyFan

theorem trace_tensor_le_shared_weights {m n : ℕ}
    (E : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ) (hE : 0 ≤ E) (hEI : E ≤ 1)
    (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin n) (Fin n) ℂ)
    (hA : A.PosSemidef) (hB : B.PosSemidef)
    (a : Fin m → ℝ) (b : Fin n → ℝ)
    (ha : hA.isHermitian.eigenvalues₀ = fun i => a (Fin.cast (Fintype.card_fin m) i))
    (hb : hB.isHermitian.eigenvalues₀ = fun i => b (Fin.cast (Fintype.card_fin n) i)) :
    (E * (A ⊗ₖ B)).trace.re ≤
      ∑ p : Fin m × Fin n, capacityIncrement p.1.val (partialSpectrum hE p.2) *
        (a p.1 * b p.2) := by
  let r := partialSpectrum hE
  let av := spectralAtNat hA.isHermitian
  let g := spectralGap hA.isHermitian
  let P := spectralPrefix hA.isHermitian
  have hg (i : ℕ) : 0 ≤ g i := spectralGap_nonneg hA i
  have htrace (i : ℕ) (hi : i ∈ Finset.range m) :
      (E * (P (i+1) ⊗ₖ B)).trace.re ≤ ∑ j : Fin n, min ((i : ℝ)+1) (r j) * b j := by
    have hi' : i+1 ≤ Fintype.card (Fin m) := by
      simpa using Nat.succ_le_of_lt (Finset.mem_range.mp hi)
    have h := projected_trace_le_capacity E hE hEI (P (i+1))
      (spectralPrefix_hermitian _ _) (spectralPrefix_idem _ _)
      ((i : ℝ)+1) (by simpa using spectralPrefix_trace hA.isHermitian (i+1) hi')
      B hB
    apply h.trans
    rw [hb]
    apply le_of_eq
    apply Fintype.sum_equiv (finCongr (Fintype.card_fin n))
    intro j
    simp [r, partialSpectrum]
  have hTensor : A ⊗ₖ B =
      ∑ i ∈ Finset.range m, (g i : ℂ) • (P (i+1) ⊗ₖ B) := by
    have he := eq_sum_spectralLayers hA.isHermitian
    rw [Fintype.card_fin] at he
    calc
      A ⊗ₖ B = (∑ i ∈ Finset.range m, (g i : ℂ) • P (i+1)) ⊗ₖ B :=
        congrArg (fun A' => A' ⊗ₖ B) he
      _ = _ := by
        ext ij kl
        simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
  have hav : av m = 0 := by
    simp [av, spectralAtNat]
  have hCoeff (i : Fin m) : av i = a i := by
    simp [av, spectralAtNat, ha]
  calc
    (E * (A ⊗ₖ B)).trace.re = ∑ i ∈ Finset.range m, g i * (E * (P (i+1) ⊗ₖ B)).trace.re := by
      simp [hTensor, Matrix.mul_sum, Matrix.trace_sum, Matrix.trace_smul,
        Complex.re_sum, Complex.mul_re]
    _ ≤ ∑ i ∈ Finset.range m, g i * (∑ j : Fin n, min ((i : ℝ)+1) (r j) * b j) :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (htrace i hi) (hg i)
    _ = _ := by
      simp only [Finset.mul_sum, Fintype.sum_prod_type]
      rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset (Fin m)))]
      apply Finset.sum_congr rfl
      intro j _
      simp_rw [← mul_assoc, ← Finset.sum_mul]
      congr 1
      rw [show (∑ i ∈ Finset.range m, g i * min ((i : ℝ)+1) (r j)) =
          ∑ i ∈ Finset.range m, av i * capacityIncrement i (r j) from
        sum_range_spectral_layers av m (r j) hav (partialSpectrum_nonneg hE j)]
      rw [← Fin.sum_univ_eq_sum_range (fun i => av i * capacityIncrement i (r j))]
      apply Finset.sum_congr rfl
      intro i _
      rw [hCoeff i]
      ring

end SeparableKyFan
