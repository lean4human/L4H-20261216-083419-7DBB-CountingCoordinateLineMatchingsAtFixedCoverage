import LineCount

namespace CoordinateCube

open Finset Set Filter Topology
open scoped Classical

variable {q d : ℕ}

theorem line_family_upper (hq : 2 ≤ q) (hd : 1 ≤ d) (θ : ℝ) :
    gkwLineMatchings q d θ ≤ ((d:ℝ)^⌊θ*(q:ℝ)^(d-1)⌋₊)*Real.exp ((q:ℝ)^(d-1)) := by
  let A := {B : Set (Point q d) | gkwCube B 1}
  let m := ⌊θ*(q:ℝ)^(d-1)⌋₊
  let L := q^(d-1)*d
  change (({P : Set (Set (Point q d)) | (∀ B ∈ P, gkwCube B 1) ∧
    P.Pairwise Disjoint ∧ P.ncard=m}.ncard:ℝ)) ≤ _
  have h : ({P : Set (Set (Point q d)) | (∀ B ∈ P, gkwCube B 1) ∧
      P.Pairwise Disjoint ∧ P.ncard=m}).ncard ≤ L.choose m := by
    have hc := Set.ncard_powerset_ncard (Set.toFinite A) m
    have a : A.ncard = L := (Set.fintypeCard_eq_ncard A).symm.trans (line_count_pos_dim hq hd)
    rw [a] at hc
    exact (Set.ncard_le_ncard (show {P : Set (Set (Point q d)) | (∀ B ∈ P, gkwCube B 1) ∧
      P.Pairwise Disjoint ∧ P.ncard=m} ⊆ {P | P ⊆ A ∧ P.ncard=m} from
      fun _ h => ⟨h.1,h.2.2⟩)).trans_eq hc
  have cm : (L.choose m:ℝ) ≤ (L:ℝ)^m/(m.factorial:ℝ) := by
    have h := Nat.descFactorial_le_pow L m
    rw [Nat.descFactorial_eq_factorial_mul_choose] at h
    apply (le_div_iff₀ (by exact_mod_cast Nat.factorial_pos m : (0:ℝ) < m.factorial)).mpr
    exact_mod_cast (mul_comm (L.choose m) m.factorial).trans_le h
  have cast : (L:ℝ) = (q:ℝ)^(d-1)*(d:ℝ) := by unfold L; push_cast; rfl
  have exp := Real.pow_div_factorial_le_exp ((q:ℝ)^(d-1)) (by positivity) m
  refine (Nat.cast_le.mpr h).trans (cm.trans ?_)
  rw [cast,mul_pow]
  rw [mul_comm _ ((d:ℝ)^m),mul_div_assoc]
  exact mul_le_mul_of_nonneg_left exp (by positivity)

end CoordinateCube
