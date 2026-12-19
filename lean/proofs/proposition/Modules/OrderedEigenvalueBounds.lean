import Mathlib

open scoped BigOperators InnerProductSpace ComplexOrder

namespace SeparableKyFan

section Subspaces

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable [FiniteDimensional ℂ E]

private def spanBasisIndices {N : ℕ} (b : OrthonormalBasis (Fin N) ℂ E)
    (s : Set (Fin N)) : Submodule ℂ E :=
  Submodule.span ℂ (Set.range fun i : s => b i)

omit [FiniteDimensional ℂ E] in
private theorem finrank_spanBasisIndices {N : ℕ} (b : OrthonormalBasis (Fin N) ℂ E)
    (s : Set (Fin N)) [Fintype s] :
    Module.finrank ℂ (spanBasisIndices b s) = Fintype.card s :=
  finrank_span_eq_card (b.orthonormal.linearIndependent.comp _ Subtype.val_injective)

omit [FiniteDimensional ℂ E] in
private theorem repr_eq_zero_of_mem_span {N : ℕ} {b : OrthonormalBasis (Fin N) ℂ E}
    {s : Set (Fin N)} {x : E} (hx : x ∈ spanBasisIndices b s)
    {j : Fin N} (hj : j ∉ s) : b.repr x j = 0 := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    have hji : j ≠ i.val := fun heq => hj (heq ▸ i.property)
    simp [OrthonormalBasis.repr_self, hji]
  | zero => simp
  | add x y _ _ hx hy => simp [map_add, hx, hy]
  | smul a x _ hx => simp [map_smul, hx]

private theorem exists_nonzero_mem_of_finrank_lt_sum (P Q : Submodule ℂ E)
    (h : Module.finrank ℂ E < Module.finrank ℂ P + Module.finrank ℂ Q) :
    ∃ x, x ∈ P ∧ x ∈ Q ∧ x ≠ 0 := by
  have hd : P ⊓ Q ≠ ⊥ := by
    intro hb
    have heq := Submodule.finrank_sup_add_finrank_inf_eq P Q
    rw [hb, finrank_bot, add_zero] at heq
    have hsup := Submodule.finrank_le (P ⊔ Q)
    omega
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hd
  exact ⟨x, hx.1, hx.2, hx0⟩

private theorem rayleighExpansion {N : ℕ} {A : E →ₗ[ℂ] E} (hA : A.IsSymmetric)
    (dim : Module.finrank ℂ E = N) (x : E) :
    Complex.re ⟪x, A x⟫_ℂ =
      ∑ j : Fin N, hA.eigenvalues dim j * ‖(hA.eigenvectorBasis dim).repr x j‖ ^ 2 := by
  let b := hA.eigenvectorBasis dim
  rw [← b.repr.inner_map_map, PiLp.inner_apply]
  change Complex.reAddGroupHom (∑ i, ⟪b.repr x i, b.repr (A x) i⟫_ℂ) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  change Complex.re (⟪b.repr x j, b.repr (A x) j⟫_ℂ) = _
  rw [hA.eigenvectorBasis_apply_self_apply dim x j]
  change Complex.re ⟪b.repr x j, (hA.eigenvalues dim j : ℂ) • b.repr x j⟫_ℂ = _
  rw [inner_smul_right]
  simp only [inner_self_eq_norm_sq_to_K, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  change hA.eigenvalues dim j * Complex.re ((‖b.repr x j‖ : ℂ) ^ 2) =
    hA.eigenvalues dim j * ‖b.repr x j‖ ^ 2
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

private theorem eigenvalues_le_of_rayleigh_le {N : ℕ} {A B : E →ₗ[ℂ] E}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (dim : Module.finrank ℂ E = N)
    (h : ∀ x, Complex.re ⟪x, A x⟫_ℂ ≤ Complex.re ⟪x, B x⟫_ℂ)
    (i : Fin N) : hA.eigenvalues dim i ≤ hB.eigenvalues dim i := by
  classical
  let s : Set (Fin N) := {j | j.val < i.val + 1}
  let t : Set (Fin N) := {j | ¬ j.val < i.val}
  let P := spanBasisIndices (hA.eigenvectorBasis dim) s
  let Q := spanBasisIndices (hB.eigenvectorBasis dim) t
  have hs : Fintype.card s = i.val + 1 := by
    change Fintype.card {j : Fin N // j.val < i.val + 1} = _
    rw [Fintype.card_subtype]
    rw [Fin.card_filter_val_lt, min_eq_right (Nat.succ_le_of_lt i.isLt)]
  have ht : Fintype.card t = N - i.val := by
    change Fintype.card {j : Fin N // ¬ j.val < i.val} = _
    rw [Fintype.card_subtype_compl (fun j : Fin N => j.val < i.val), Fintype.card_fin,
      Fintype.card_subtype]
    rw [Fin.card_filter_val_lt, min_eq_right i.isLt.le]
  have hp : Module.finrank ℂ P = i.val + 1 :=
    (finrank_spanBasisIndices _ s).trans hs
  have hq : Module.finrank ℂ Q = N - i.val :=
    (finrank_spanBasisIndices _ t).trans ht
  obtain ⟨x, hxP, hxQ, hx0⟩ := exists_nonzero_mem_of_finrank_lt_sum P Q (by
    rw [dim, hp, hq]
    have := i.isLt
    omega)
  let normWeight (b : OrthonormalBasis (Fin N) ℂ E) (j : Fin N) :=
    ‖b.repr x j‖ ^ 2
  have weightSum (b : OrthonormalBasis (Fin N) ℂ E) : ∑ j, normWeight b j = ‖x‖ ^ 2 := by
    simpa [normWeight] using (EuclideanSpace.norm_sq_eq (b.repr x)).symm
  have lower : hA.eigenvalues dim i * ‖x‖ ^ 2 ≤ Complex.re ⟪x, A x⟫_ℂ := by
    rw [rayleighExpansion hA dim, ← weightSum (hA.eigenvectorBasis dim), Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : j ∈ s
    · have hji : j ≤ i := Fin.le_iff_val_le_val.mpr (Nat.le_of_lt_succ hj)
      exact mul_le_mul_of_nonneg_right (hA.eigenvalues_antitone dim hji) (sq_nonneg _)
    · have hzero := repr_eq_zero_of_mem_span hxP hj
      simp [normWeight, hzero]
  have upper : Complex.re ⟪x, B x⟫_ℂ ≤ hB.eigenvalues dim i * ‖x‖ ^ 2 := by
    rw [rayleighExpansion hB dim, ← weightSum (hB.eigenvectorBasis dim), Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    by_cases hj : j ∈ t
    · have hij : i ≤ j := Fin.le_iff_val_le_val.mpr (Nat.le_of_not_gt hj)
      exact mul_le_mul_of_nonneg_right (hB.eigenvalues_antitone dim hij) (sq_nonneg _)
    · have hzero := repr_eq_zero_of_mem_span hxQ hj
      simp [normWeight, hzero]
  exact le_of_mul_le_mul_right (lower.trans ((h x).trans upper)) (sq_pos_of_pos (norm_pos_iff.mpr hx0))

end Subspaces

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A B : Matrix ι ι ℂ}

private theorem matrixRayleigh_le (h : (B - A).PosSemidef) (x : EuclideanSpace ℂ ι) :
    Complex.re ⟪x, A.toEuclideanLin x⟫_ℂ ≤ Complex.re ⟪x, B.toEuclideanLin x⟫_ℂ := by
  have hnonneg := h.dotProduct_mulVec_nonneg (x : ι → ℂ)
  have hreal := (RCLike.nonneg_iff.mp hnonneg).1
  simp only [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply,
    Matrix.sub_mulVec, dotProduct_sub, map_sub] at *
  rw [dotProduct_comm (B.mulVec x.ofLp), dotProduct_comm (A.mulVec x.ofLp)]
  exact sub_nonneg.mp hreal

/-- Adding a positive semidefinite Hermitian difference increases each
ordered eigenvalue. The proof intersects the corresponding eigenvector subspaces. -/
theorem eigenvalues₀_le_of_posSemidef_sub
    (hA : A.IsHermitian) (hB : B.IsHermitian) (h : (B - A).PosSemidef)
    (i : Fin (Fintype.card ι)) : hA.eigenvalues₀ i ≤ hB.eigenvalues₀ i :=
  eigenvalues_le_of_rayleigh_le
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA)
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hB)
    finrank_euclideanSpace (matrixRayleigh_le h) i

/-- A positive semidefinite upper difference from the scalar matrix bounds
each ordered eigenvalue by the scalar. -/
theorem eigenvalues₀_le_of_posSemidef_scalar_sub (hA : A.IsHermitian) (r : ℝ)
    (h : ((r : ℂ) • (1 : Matrix ι ι ℂ) - A).PosSemidef)
    (i : Fin (Fintype.card ι)) : hA.eigenvalues₀ i ≤ r := by
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  let x := hT.eigenvectorBasis finrank_euclideanSpace i
  have hx := matrixRayleigh_le h x
  change Complex.re ⟪x, A.toEuclideanLin x⟫_ℂ ≤
    Complex.re ⟪x, ((r : ℂ) • (1 : Matrix ι ι ℂ)).toEuclideanLin x⟫_ℂ at hx
  have hleft : A.toEuclideanLin x = (hA.eigenvalues₀ i : ℂ) • x :=
    hT.apply_eigenvectorBasis finrank_euclideanSpace i
  have hright : ((r : ℂ) • (1 : Matrix ι ι ℂ)).toEuclideanLin x = (r : ℂ) • x := by
    apply WithLp.ofLp_injective
    simp [Matrix.toLpLin_apply, Matrix.smul_mulVec]
  rw [hleft, hright] at hx
  have hnorm : ‖x‖ = 1 := (hT.eigenvectorBasis finrank_euclideanSpace).orthonormal.norm_eq_one i
  simpa [inner_smul_right, inner_self_eq_norm_sq_to_K, hnorm] using hx

end SeparableKyFan
