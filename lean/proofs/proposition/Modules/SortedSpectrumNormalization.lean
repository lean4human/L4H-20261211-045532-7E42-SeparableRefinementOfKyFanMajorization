import Mathlib

open Matrix Polynomial
open scoped Matrix BigOperators

namespace SeparableKyFan

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem roots_real_diagonal {d : ℕ} (s : Fin d → ℝ) :
    ((Matrix.diagonal fun i => (s i : ℂ)).charpoly.roots.map Complex.re) =
      (List.ofFn s : Multiset ℝ) := by
  rw [Matrix.charpoly_diagonal, Polynomial.roots_prod]
  · simp_rw [Polynomial.roots_X_sub_C]
    simp [Fin.univ_val_map, List.map_ofFn, Function.comp_def]
  · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]

theorem sorted_roots_real_diagonal {d : ℕ} (s : Fin d → ℝ) (hs : Antitone s) :
    ((Matrix.diagonal fun i => (s i : ℂ)).charpoly.roots.map Complex.re).sort (· ≥ ·) =
      List.ofFn s := by
  rw [roots_real_diagonal, Multiset.coe_sort]
  apply List.mergeSort_of_pairwise
  simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
  exact hs.sortedGE_ofFn

theorem eigenvalues₀_eq_of_sorted_charpoly (A : Matrix ι ι ℂ) (hA : A.IsHermitian)
    (s : Fin (Fintype.card ι) → ℝ) (hs : Antitone s)
    (h : A.charpoly = (Matrix.diagonal fun i => (s i : ℂ)).charpoly) :
    hA.eigenvalues₀ = s := by
  have hw := hA.sort_roots_charpoly_eq_eigenvalues₀
  change (A.charpoly.roots.map Complex.re).sort (· ≥ ·) = List.ofFn hA.eigenvalues₀ at hw
  rw [h, sorted_roots_real_diagonal s hs] at hw
  exact List.ofFn_inj.mp hw.symm

theorem eigenvalues₀_eq_cast_of_sorted_charpoly (A : Matrix ι ι ℂ) (hA : A.IsHermitian)
    {d : ℕ} (hc : Fintype.card ι = d) (s : Fin d → ℝ) (hs : Antitone s)
    (h : A.charpoly = (Matrix.diagonal fun i => (s i : ℂ)).charpoly) :
    hA.eigenvalues₀ = fun i => s (Fin.cast hc i) := by
  subst d
  simpa using eigenvalues₀_eq_of_sorted_charpoly A hA s hs h

end SeparableKyFan
