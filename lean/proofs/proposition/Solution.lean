import Target
import SharedTraceWeights
import AlignedWeights

open Matrix SeparableKyFan
open scoped Matrix BigOperators Kronecker ComplexOrder MatrixOrder

theorem wishpool_solution : wishpool_target_prop := by
  dsimp only [wishpool_target_prop]
  intro m n A0 A1 B0 B1 a0 a1 b0 b1 hA0 hA1 hB0 hB1 x y hx hy hX hY
  obtain ⟨hA0H, hA0Ord, hA0Nonneg, hA0Char⟩ := hA0
  obtain ⟨hA1H, hA1Ord, hA1Nonneg, hA1Char⟩ := hA1
  obtain ⟨hB0H, hB0Ord, hB0Nonneg, hB0Char⟩ := hB0
  obtain ⟨hB1H, hB1Ord, hB1Nonneg, hB1Char⟩ := hB1
  let T := A0 ⊗ₖ B0 + A1 ⊗ₖ B1
  let c : Fin m × Fin n → ℝ := fun p => a0 p.1 * b0 p.2 + a1 p.1 * b1 p.2
  let D := Matrix.diagonal (fun p => (c p : ℂ))
  change T.charpoly = (Matrix.diagonal fun i => (x i : ℂ)).charpoly at hX
  change D.charpoly = (Matrix.diagonal fun i => (y i : ℂ)).charpoly at hY
  have hA0P := posSemidef_of_sorted_charpoly A0 hA0H (Fintype.card_fin m) a0 hA0Ord hA0Nonneg hA0Char
  have hA1P := posSemidef_of_sorted_charpoly A1 hA1H (Fintype.card_fin m) a1 hA1Ord hA1Nonneg hA1Char
  have hB0P := posSemidef_of_sorted_charpoly B0 hB0H (Fintype.card_fin n) b0 hB0Ord hB0Nonneg hB0Char
  have hB1P := posSemidef_of_sorted_charpoly B1 hB1H (Fintype.card_fin n) b1 hB1Ord hB1Nonneg hB1Char
  have hTH : T.IsHermitian := ((hA0P.kronecker hB0P).add (hA1P.kronecker hB1P)).isHermitian
  have hCard : Fintype.card (Fin m × Fin n) = m * n := by simp
  have hTspec := eigenvalues₀_eq_cast_of_sorted_charpoly T hTH hCard x hx hX
  have hA0spec := eigenvalues₀_eq_cast_of_sorted_charpoly A0 hA0P.isHermitian (Fintype.card_fin m) a0 hA0Ord hA0Char
  have hA1spec := eigenvalues₀_eq_cast_of_sorted_charpoly A1 hA1P.isHermitian (Fintype.card_fin m) a1 hA1Ord hA1Char
  have hB0spec := eigenvalues₀_eq_cast_of_sorted_charpoly B0 hB0P.isHermitian (Fintype.card_fin n) b0 hB0Ord hB0Char
  have hB1spec := eigenvalues₀_eq_cast_of_sorted_charpoly B1 hB1P.isHermitian (Fintype.card_fin n) b1 hB1Ord hB1Char
  constructor
  · intro k _ hk
    let E := spectralPrefix hTH k
    have hE : 0 ≤ E := (spectralPrefix_positive hTH k).nonneg
    have hE1 : E ≤ 1 := spectralPrefix_le_one hTH k
    let w : Fin m × Fin n → ℝ := fun p => capacityIncrement p.1.val (partialSpectrum hE p.2)
    have hlo (p : Fin m × Fin n) : 0 ≤ w p := capacityIncrement_nonneg _ _
    have hhi (p : Fin m × Fin n) : w p ≤ 1 := capacityIncrement_le_one _ _
    have hm : ∑ p, w p = (k : ℝ) := by
      change (∑ p : Fin m × Fin n, capacityIncrement p.1.val (partialSpectrum hE p.2)) = _
      rw [sum_prod_capacityIncrement _ (partialSpectrum_nonneg hE)
        (partialSpectrum_le_dimension hE hE1), sum_partialSpectrum hE]
      change (spectralPrefix hTH k).trace.re = _
      rw [spectralPrefix_trace hTH k (hCard ▸ hk.le)]
      simp
    have hTtrace : (E * T).trace.re = ∑ i ∈ Finset.univ.filter
        (fun i : Fin (m*n) => i.val < k), x i := by
      change (spectralPrefix hTH k * T).trace.re = _
      rw [spectralPrefix_trace_mul, hTspec]
      simp only [Complex.re_sum, apply_ite, Complex.ofReal_re, Complex.zero_re,
        Finset.sum_filter]
      apply Fintype.sum_equiv (finCongr hCard)
      intro i
      rfl
    rw [← hTtrace]
    apply le_trans _ (sum_aligned_weights_le_sorted_prefix c w y hy hY hk hlo hhi hm)
    have h0 := trace_tensor_le_shared_weights E hE hE1 A0 B0 hA0P hB0P a0 b0 hA0spec hB0spec
    have h1 := trace_tensor_le_shared_weights E hE hE1 A1 B1 hA1P hB1P a1 b1 hA1spec hB1spec
    change (E * (A0 ⊗ₖ B0 + A1 ⊗ₖ B1)).trace.re ≤ ∑ p, w p * c p
    rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
    unfold c
    simp_rw [mul_add]
    rw [Finset.sum_add_distrib]
    exact add_le_add h0 h1
  · have hEq : T.trace = D.trace :=
      aligned_trace A0 A1 B0 B1 a0 a1 b0 b1 hA0Char hA1Char hB0Char hB1Char
    rw [trace_eq_of_real_diagonal_charpoly T x hX, trace_eq_of_real_diagonal_charpoly D y hY] at hEq
    exact Complex.ofReal_injective hEq
