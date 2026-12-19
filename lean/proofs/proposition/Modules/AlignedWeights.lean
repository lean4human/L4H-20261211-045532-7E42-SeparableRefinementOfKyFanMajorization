import SortedSpectrumNormalization

namespace SeparableKyFan

open scoped BigOperators

private theorem roots_real_diagonal_fintype {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → ℝ) :
    ((Matrix.diagonal fun p => (c p : ℂ)).charpoly.roots.map Complex.re) =
      Finset.univ.val.map c := by
  rw [Matrix.charpoly_diagonal, Polynomial.roots_prod]
  · simp_rw [Polynomial.roots_X_sub_C]
    simp
  · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]

private theorem sum_apply_eq_of_real_diagonal_charpoly_eq
    {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (c : ι → ℝ) (y : Fin d → ℝ)
    (hchar : (Matrix.diagonal fun p => (c p : ℂ)).charpoly =
      (Matrix.diagonal fun i => (y i : ℂ)).charpoly) (f : ℝ → ℝ) :
    (∑ p, f (c p)) = ∑ i, f (y i) := by
  have hroots : (Finset.univ.val.map c : Multiset ℝ) = (List.ofFn y : Multiset ℝ) := by
    rw [← roots_real_diagonal_fintype c, ← roots_real_diagonal y, hchar]
  have hsum := congrArg (fun s : Multiset ℝ => (s.map f).sum) hroots
  change ((Finset.univ.val.map c).map f).sum = (((List.ofFn y : List ℝ) : Multiset ℝ).map f).sum at hsum
  rw [Multiset.map_map, Multiset.map_coe, List.map_ofFn] at hsum
  exact hsum.trans List.sum_ofFn

/-- A unit-capped weighting of the aligned diagonal is bounded by the matching
prefix of the sorted spectrum. -/
theorem sum_aligned_weights_le_sorted_prefix {m n : ℕ}
    (c w : Fin m × Fin n → ℝ) (y : Fin (m * n) → ℝ) (hy : Antitone y)
    (hchar : (Matrix.diagonal fun p => (c p : ℂ)).charpoly =
      (Matrix.diagonal fun i => (y i : ℂ)).charpoly)
    {k : ℕ} (hk : k < m * n)
    (hlo : ∀ p, 0 ≤ w p) (hhi : ∀ p, w p ≤ 1)
    (hmass : ∑ p, w p = (k : ℝ)) :
    (∑ p, w p * c p) ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (m * n) => i.val < k), y i := by
  let t := y ⟨k, hk⟩
  let s := Finset.univ.filter (fun i : Fin (m * n) => i.val < k)
  have hc : s.card = k := by
    simp [s, Fin.card_filter_val_lt, hk.le]
  have hcentred :
      (∑ p, w p * (c p - t)) ≤ ∑ p, max (c p - t) 0 := by
    apply Finset.sum_le_sum
    intro p _
    rcases le_total 0 (c p - t) with hnonneg | hnonpos
    · rw [max_eq_left hnonneg]
      simpa using mul_le_mul_of_nonneg_right (hhi p) hnonneg
    · rw [max_eq_right hnonpos]
      exact mul_nonpos_of_nonneg_of_nonpos (hlo p) hnonpos
  have hycentred : (∑ i, max (y i - t) 0) = ∑ i ∈ s, (y i - t) := by
    rw [show s = Finset.univ.filter (fun i : Fin (m * n) => i.val < k) from rfl,
      Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i.val < k
    · have hti : t ≤ y i := hy (Fin.le_def.mpr hi.le)
      simp [hi, max_eq_left (sub_nonneg.mpr hti)]
    · have hti : y i ≤ t := hy (Fin.le_def.mpr (le_of_not_gt hi))
      simp [hi, max_eq_right (sub_nonpos.mpr hti)]
  have hcap := hcentred.trans_eq
    ((sum_apply_eq_of_real_diagonal_charpoly_eq c y hchar
      (fun a => max (a - t) 0)).trans hycentred)
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hmass,
    Finset.sum_const, hc, nsmul_eq_mul] at hcap
  change (∑ p, w p * c p) ≤ ∑ i ∈ s, y i
  linarith


end SeparableKyFan
