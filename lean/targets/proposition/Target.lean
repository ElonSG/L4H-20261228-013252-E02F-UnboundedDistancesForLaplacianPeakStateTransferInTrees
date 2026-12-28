import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Analysis.Complex.Exponential

abbrev TreePeakMatrix (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def treePeakResolution {n : ℕ} (L : TreePeakMatrix n)
    (S : Finset ℝ) (P : ℝ → TreePeakMatrix n) : Prop :=
  (∑ θ ∈ S, P θ) = 1 ∧
  (∀ θ ∈ S, P θ ≠ 0 ∧ (P θ).IsSymm ∧ P θ * P θ = P θ ∧
    L * P θ = θ • P θ) ∧
  ∀ θ ∈ S, ∀ φ ∈ S, θ ≠ φ → P θ * P φ = 0

def treePeakAtPair {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) : Prop := by
  classical
  exact ∃ (S : Finset ℝ) (P : ℝ → TreePeakMatrix n) (t : ℝ),
    treePeakResolution (G.lapMatrix ℝ) S P ∧
    ‖∑ θ ∈ S, Complex.exp (Complex.I * (t : ℂ) * (θ : ℂ)) * (P θ u v : ℂ)‖ =
      ∑ θ ∈ S, |P θ u v|

def wishpool_target_prop : Prop :=
  ∀ D : ℕ, ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (u v : Fin n),
    G.IsTree ∧ u ≠ v ∧ D < G.dist u v ∧ treePeakAtPair G u v
