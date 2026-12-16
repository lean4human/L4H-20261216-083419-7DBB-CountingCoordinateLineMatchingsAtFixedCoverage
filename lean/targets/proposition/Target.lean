import Mathlib

open Filter Topology
open scoped Classical

abbrev GKWPoint (q d : ℕ) := Fin d → Fin q

def gkwCube {q d : ℕ} (B : Set (GKWPoint q d)) (r : ℕ) : Prop :=
  ∃ (S : Finset (Fin d)) (a : GKWPoint q d),
    S.card = r ∧ B = {x | ∀ i, i ∉ S → x i = a i}

noncomputable def gkwLineMatchings (q d : ℕ) (θ : ℝ) : ℝ :=
  ({P : Set (Set (GKWPoint q d)) |
    (∀ B ∈ P, gkwCube B 1) ∧ P.Pairwise Disjoint ∧
    P.ncard = ⌊θ * (q : ℝ)^(d-1)⌋₊}.ncard : ℝ)

def wishpool_target_prop : Prop :=
  ∀ q : ℕ, 2 ≤ q → ∀ θ : ℝ, 0 < θ → θ < 1 →
    Tendsto (fun d : ℕ =>
      Real.log (gkwLineMatchings q d θ) / ((q : ℝ)^d * Real.log d))
      atTop (𝓝 (θ / (q : ℝ)))
