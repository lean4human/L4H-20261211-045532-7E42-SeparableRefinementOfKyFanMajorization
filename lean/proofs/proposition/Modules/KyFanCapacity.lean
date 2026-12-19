import Mathlib

namespace SeparableKyFan

open scoped BigOperators

/-- The increase in a clipped capacity when the rank bound increases by one. -/
def capacityIncrement (i : ℕ) (r : ℝ) : ℝ :=
  min ((i : ℝ) + 1) r - min (i : ℝ) r

theorem capacityIncrement_nonneg (i : ℕ) (r : ℝ) :
    0 ≤ capacityIncrement i r := by
  unfold capacityIncrement
  exact sub_nonneg.mpr (min_le_min (by linarith) le_rfl)

theorem capacityIncrement_le_one (i : ℕ) (r : ℝ) :
    capacityIncrement i r ≤ 1 := by
  unfold capacityIncrement
  by_cases h : r ≤ (i : ℝ)
  · rw [min_eq_right (by linarith), min_eq_right h]
    linarith
  · rw [min_eq_left (le_of_not_ge h)]
    linarith [min_le_left ((i : ℝ) + 1) r]

theorem sum_range_capacityIncrement (n : ℕ) (r : ℝ) :
    ∑ i ∈ Finset.range n, capacityIncrement i r = min (n : ℝ) r - min 0 r := by
  induction n with
  | zero => simp
  | succ n hn =>
      rw [Finset.sum_range_succ, hn, capacityIncrement, Nat.cast_succ]
      ring

theorem sum_prod_capacityIncrement {m n : ℕ} (r : Fin n → ℝ)
    (hlo : ∀ j, 0 ≤ r j) (hhi : ∀ j, r j ≤ (m : ℝ)) :
    (∑ p : Fin m × Fin n, capacityIncrement p.1.val (r p.2)) = ∑ j, r j := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fin.sum_univ_eq_sum_range (fun i => capacityIncrement i (r j)),
    sum_range_capacityIncrement]
  simp [min_eq_right (hhi j), min_eq_left (hlo j)]

theorem sum_range_spectral_layers (a : ℕ → ℝ) (n : ℕ) (r : ℝ)
    (ha : a n = 0) (hr : 0 ≤ r) :
    (∑ i ∈ Finset.range n, (a i - a (i + 1)) * min ((i : ℝ) + 1) r) =
      ∑ i ∈ Finset.range n, a i * capacityIncrement i r := by
  have hparts (m : ℕ) :
      (∑ i ∈ Finset.range m, (a i - a (i + 1)) * min ((i : ℝ) + 1) r) =
        (∑ i ∈ Finset.range m, a i * capacityIncrement i r) +
          a 0 * min 0 r - a m * min (m : ℝ) r := by
    induction m with
    | zero => simp
    | succ m hm =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, hm, capacityIncrement,
          Nat.cast_succ]
        ring
  simpa [ha, min_eq_left hr] using hparts n

/-- A selected set of largest values maximizes a linear sum over weights
in the unit interval with prescribed integral mass. -/
theorem sum_mul_le_sum_selected {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v w : ι → ℝ) (s : Finset ι) (t : ℝ)
    (hlo : ∀ i, 0 ≤ w i) (hhi : ∀ i, w i ≤ 1)
    (hmass : ∑ i, w i = (s.card : ℝ))
    (hin : ∀ i ∈ s, t ≤ v i) (hout : ∀ i ∉ s, v i ≤ t) :
    ∑ i, w i * v i ≤ ∑ i ∈ s, v i := by
  have hpoint (i : ι) :
      w i * (v i - t) ≤ if i ∈ s then v i - t else 0 := by
    split_ifs with hi
    · simpa using mul_le_mul_of_nonneg_right (hhi i) (sub_nonneg.mpr (hin i hi))
    · exact mul_nonpos_of_nonneg_of_nonpos (hlo i) (sub_nonpos.mpr (hout i hi))
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hpoint i)
  simp only [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter] at hsum
  rw [Finset.sum_sub_distrib] at hsum
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hmass,
    Finset.sum_const, nsmul_eq_mul] at hsum
  linarith

theorem sum_mul_le_sorted_prefix {n : ℕ} (v w : Fin n → ℝ) (hv : Antitone v)
    {k : ℕ} (hk : k < n)
    (hlo : ∀ i, 0 ≤ w i) (hhi : ∀ i, w i ≤ 1) (hmass : ∑ i, w i = (k : ℝ)) :
    ∑ i, w i * v i ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < k), v i := by
  let s := Finset.univ.filter (fun i : Fin n => i.val < k)
  have hc : s.card = k := by
    simp [s, Fin.card_filter_val_lt, hk.le]
  refine sum_mul_le_sum_selected v w s (v ⟨k, hk⟩) hlo hhi (hc ▸ hmass) ?_ ?_
  · intro i hi
    apply hv
    have hi' : i.val < k := by simpa [s] using hi
    exact Fin.le_def.mpr hi'.le
  · intro i hi
    apply hv
    have hi' : ¬ i.val < k := by simpa [s] using hi
    exact Fin.le_def.mpr (le_of_not_gt hi')


end SeparableKyFan
