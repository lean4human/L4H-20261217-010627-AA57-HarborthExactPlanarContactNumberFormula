import Mathlib

private def isUnitSeparated {n : ℕ} (points : Fin n → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ i j : Fin n, i ≠ j → 1 ≤ dist (points i) (points j)

private noncomputable def contactCount {n : ℕ}
    (points : Fin n → EuclideanSpace ℝ (Fin 2)) : ℕ := by
  classical
  exact (Finset.univ.filter fun pair : Fin n × Fin n =>
    pair.1 < pair.2 ∧ dist (points pair.1) (points pair.2) = 1).card

private def isPlanarContactNumber (n value : ℕ) : Prop :=
  (∀ points : Fin n → EuclideanSpace ℝ (Fin 2),
    isUnitSeparated points → contactCount points ≤ value) ∧
  ∃ points : Fin n → EuclideanSpace ℝ (Fin 2),
    isUnitSeparated points ∧ contactCount points = value

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    isPlanarContactNumber n (Nat.floor (3 * (n : ℝ) - Real.sqrt (12 * (n : ℝ) - 3)))
