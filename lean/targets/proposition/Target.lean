import Mathlib

def wishpool_target_prop : Prop :=
  let positiveSpectrum := fun (d : ℕ) (M : Matrix (Fin d) (Fin d) ℂ)
      (s : Fin d → ℝ) =>
    M.IsHermitian ∧ Antitone s ∧ (∀ i, 0 ≤ s i) ∧
      M.charpoly = (Matrix.diagonal (fun i => (s i : ℂ))).charpoly
  ∀ (m n : ℕ)
    (A0 A1 : Matrix (Fin m) (Fin m) ℂ)
    (B0 B1 : Matrix (Fin n) (Fin n) ℂ)
    (a0 a1 : Fin m → ℝ) (b0 b1 : Fin n → ℝ),
    positiveSpectrum m A0 a0 →
    positiveSpectrum m A1 a1 →
    positiveSpectrum n B0 b0 →
    positiveSpectrum n B1 b1 →
    let T : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ :=
      Matrix.of (fun i j =>
        A0 i.1 j.1 * B0 i.2 j.2 + A1 i.1 j.1 * B1 i.2 j.2)
    let D : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ :=
      Matrix.diagonal (fun i =>
        ((a0 i.1 * b0 i.2 + a1 i.1 * b1 i.2 : ℝ) : ℂ))
    ∀ (x y : Fin (m * n) → ℝ),
      Antitone x → Antitone y →
      T.charpoly = (Matrix.diagonal (fun i => (x i : ℂ))).charpoly →
      D.charpoly = (Matrix.diagonal (fun i => (y i : ℂ))).charpoly →
      (∀ k : ℕ, 0 < k → k < m * n →
        Finset.sum (Finset.univ.filter (fun i : Fin (m * n) => i.val < k)) x ≤
          Finset.sum (Finset.univ.filter (fun i : Fin (m * n) => i.val < k)) y) ∧
      Finset.sum Finset.univ x = Finset.sum Finset.univ y
