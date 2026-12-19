import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Trace

namespace SeparableKyFan

open scoped BigOperators ComplexOrder Kronecker Matrix MatrixOrder

/-- Sum the diagonal blocks indexed by the first tensor factor. -/
def partialTraceLeft {ι κ : Type*} [Fintype ι]
    (E : Matrix (ι × κ) (ι × κ) ℂ) : Matrix κ κ ℂ :=
  fun i j => ∑ a, E (a, i) (a, j)

section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem trace_partialTraceLeft (E : Matrix (ι × κ) (ι × κ) ℂ) :
    (partialTraceLeft E).trace = E.trace := by
  exact (Fintype.sum_prod_type_right fun p : ι × κ => E p p).symm

omit [Fintype κ] in
theorem partialTraceLeft_posSemidef {E : Matrix (ι × κ) (ι × κ) ℂ}
    (hE : E.PosSemidef) : (partialTraceLeft E).PosSemidef := by
  have eq_blocks : partialTraceLeft E =
      ∑ a : ι, E.submatrix (fun b : κ => (a, b)) (fun b : κ => (a, b)) := by
    ext i j
    rw [Matrix.sum_apply]
    rfl
  rw [eq_blocks]
  exact Matrix.posSemidef_sum _ (fun a _ => hE.submatrix (fun b => (a, b)))

omit [Fintype κ] in
theorem partialTraceLeft_sub (E F : Matrix (ι × κ) (ι × κ) ℂ) :
    partialTraceLeft (E - F) = partialTraceLeft E - partialTraceLeft F := by
  ext i j
  simp [partialTraceLeft, Finset.sum_sub_distrib]

omit [Fintype κ] in
theorem partialTraceLeft_kronecker (P : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    partialTraceLeft (P ⊗ₖ B) = Matrix.trace P • B := by
  ext i j
  simp [partialTraceLeft, Matrix.trace, Finset.sum_mul]

variable [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq ι] in
private theorem partialTraceLeft_first_cycle (E : Matrix (ι × κ) (ι × κ) ℂ)
    (P : Matrix ι ι ℂ) :
    partialTraceLeft ((P ⊗ₖ (1 : Matrix κ κ ℂ)) * E) =
      partialTraceLeft (E * (P ⊗ₖ (1 : Matrix κ κ ℂ))) := by
  ext i j
  simp only [partialTraceLeft, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kronecker_apply, Matrix.one_apply, mul_ite, ite_mul, mul_one, mul_zero,
    zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  simp only [mul_comm]

omit [DecidableEq κ] in
theorem partialTraceLeft_mul_kronecker_right (E : Matrix (ι × κ) (ι × κ) ℂ)
    (B : Matrix κ κ ℂ) :
    partialTraceLeft (E * ((1 : Matrix ι ι ℂ) ⊗ₖ B)) = partialTraceLeft E * B := by
  ext i j
  simp only [partialTraceLeft, Matrix.mul_apply, Fintype.sum_prod_type_right,
    Matrix.kronecker_apply, Matrix.one_apply, ite_mul, mul_ite, one_mul, mul_zero,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul]
  exact Finset.sum_comm

/-- The partial trace after weighting the first tensor factor by a projection. -/
def projectedPartialTrace (E : Matrix (ι × κ) (ι × κ) ℂ) (P : Matrix ι ι ℂ) :
    Matrix κ κ ℂ :=
  partialTraceLeft (E * (P ⊗ₖ (1 : Matrix κ κ ℂ)))

omit [DecidableEq ι] in
private theorem projectedPartialTrace_eq_compression (E : Matrix (ι × κ) (ι × κ) ℂ)
    (P : Matrix ι ι ℂ) (hPP : P * P = P) :
    projectedPartialTrace E P =
      partialTraceLeft ((P ⊗ₖ (1 : Matrix κ κ ℂ)) * E * (P ⊗ₖ (1 : Matrix κ κ ℂ))) := by
  symm
  rw [Matrix.mul_assoc, partialTraceLeft_first_cycle,
    Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hPP, Matrix.one_mul]
  rfl

omit [DecidableEq ι] in
theorem projectedPartialTrace_nonneg {E : Matrix (ι × κ) (ι × κ) ℂ}
    {P : Matrix ι ι ℂ} (hE : 0 ≤ E) (hP : P.IsHermitian) (hPP : P * P = P) :
    0 ≤ projectedPartialTrace E P := by
  rw [projectedPartialTrace_eq_compression E P hPP]
  apply Matrix.PosSemidef.nonneg
  apply partialTraceLeft_posSemidef
  have h := (Matrix.nonneg_iff_posSemidef.mp hE).mul_mul_conjTranspose_same
    (P ⊗ₖ (1 : Matrix κ κ ℂ))
  simpa only [Matrix.conjTranspose_kronecker, hP.eq, Matrix.conjTranspose_one] using h

theorem projectedPartialTrace_le_trace_smul_one {E : Matrix (ι × κ) (ι × κ) ℂ}
    {P : Matrix ι ι ℂ} (hE : E ≤ 1) (hP : P.IsHermitian) (hPP : P * P = P) :
    projectedPartialTrace E P ≤ Matrix.trace P • (1 : Matrix κ κ ℂ) := by
  have h := projectedPartialTrace_nonneg
    (E := 1 - E) (Matrix.PosSemidef.nonneg (Matrix.le_iff.mp hE)) hP hPP
  rw [Matrix.le_iff]
  rw [projectedPartialTrace, Matrix.sub_mul, Matrix.one_mul,
    partialTraceLeft_sub, partialTraceLeft_kronecker, ← projectedPartialTrace] at h
  exact Matrix.nonneg_iff_posSemidef.mp h

theorem projectedPartialTrace_le_partialTraceLeft {E : Matrix (ι × κ) (ι × κ) ℂ}
    {P : Matrix ι ι ℂ} (hE : 0 ≤ E) (hP : P.IsHermitian) (hPP : P * P = P) :
    projectedPartialTrace E P ≤ partialTraceLeft E := by
  have hcHermitian : (1 - P).IsHermitian := Matrix.isHermitian_one.sub hP
  have hcIdempotent : (1 - P) * (1 - P) = 1 - P := by
    simp [sub_mul, mul_sub, hPP]
  have hcTensor : ((1 - P) ⊗ₖ (1 : Matrix κ κ ℂ)) = 1 - (P ⊗ₖ (1 : Matrix κ κ ℂ)) := by
    ext ⟨i, j⟩ ⟨k, l⟩
    rw [Matrix.sub_apply, ← Matrix.one_kronecker_one]
    simp only [Matrix.kronecker_apply, Matrix.sub_apply, sub_mul]
  have h := projectedPartialTrace_nonneg hE hcHermitian hcIdempotent
  rw [projectedPartialTrace, hcTensor, Matrix.mul_sub, Matrix.mul_one,
    partialTraceLeft_sub, ← projectedPartialTrace] at h
  exact Matrix.le_iff.mpr (Matrix.nonneg_iff_posSemidef.mp h)

theorem trace_mul_kronecker_eq_trace_projectedPartialTrace_mul
    (E : Matrix (ι × κ) (ι × κ) ℂ) (P : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    (E * (P ⊗ₖ B)).trace = (projectedPartialTrace E P * B).trace := by
  rw [projectedPartialTrace, ← partialTraceLeft_mul_kronecker_right,
    trace_partialTraceLeft, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul]


end

end SeparableKyFan
