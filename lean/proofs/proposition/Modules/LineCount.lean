import CubeGeometry

namespace CoordinateCube

open Finset Set
open scoped Classical BigOperators

variable {q d : ℕ}

abbrev Line (q d : ℕ) := ↥{B : Set (Point q d) | gkwCube B 1}

theorem line_count (hq : 2 ≤ q) :
    (Fintype.card (Line q d))*q = q^d*d := by
  let S := (Set.toFinite {B : Set (Point q d) | gkwCube B 1}).toFinset
  let pairs := S.sigma (fun B => (Set.toFinite B).toFinset)
  have one (B : Set (Point q d)) (h : B ∈ S) : ((Set.toFinite B).toFinset).card = q := by
    have line : gkwCube B 1 := by simpa [S] using h
    rw [← Set.ncard_eq_toFinset_card,cube_card line,pow_one]
  have cs : S.card = Fintype.card (Line q d) := by
    rw [← Set.ncard_eq_toFinset_card,Set.fintypeCard_eq_ncard]
  have a : pairs.card = (Fintype.card (Line q d))*q := by
    rw [Finset.card_sigma,← cs]
    calc
      _ = ∑ _ ∈ S, q := Finset.sum_congr rfl one
      _ = _ := by simp
  let P : Finset (Point q d) := Finset.univ
  let l (v : Point q d) := (Set.toFinite {B : Set (Point q d) | v ∈ B ∧ gkwCube B 1}).toFinset
  let dual := P.sigma l
  have b : dual.card = q^d*d := by
    rw [Finset.card_sigma]
    calc
      _ = ∑ _ ∈ P,d := by
        apply Finset.sum_congr rfl
        intro v hv
        rw [← Set.ncard_eq_toFinset_card]
        simpa only [Nat.choose_one_right] using (directions_at_vertex (r := 1) hq v)
      _ = _ := by simp [P,Point,GKWPoint]
  have e : pairs.card = dual.card := by
    apply Finset.card_bij (fun (x : Sigma (fun _ : Set (Point q d) => Point q d)) _ =>
      (⟨x.2,x.1⟩ : Sigma (fun _ : Point q d => Set (Point q d))))
    · intro x hx
      obtain ⟨B,v⟩ := x
      have p := Finset.mem_sigma.mp hx
      have hv : v ∈ B := by simpa using p.2
      have hb : gkwCube B 1 := by simpa [S] using p.1
      exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,by simp [l,hv,hb]⟩
    · intro x hx y hy eq
      cases x
      cases y
      cases eq
      rfl
    · intro y hy
      obtain ⟨v,B⟩ := y
      have h : v ∈ B ∧ gkwCube B 1 := by simpa [l] using (Finset.mem_sigma.mp hy).2
      exact ⟨⟨B,v⟩,Finset.mem_sigma.mpr ⟨by simp [S,h.2],by simp [h.1]⟩,rfl⟩
  exact a.symm.trans (e.trans b)

theorem line_count_pos_dim (hq : 2 ≤ q) (hd : 1 ≤ d) :
    Fintype.card (Line q d) = q^(d-1)*d := by
  have eq := line_count (d := d) hq
  have pow : q^d = q^(d-1)*q := by
    nth_rw 1 [show d = d-1+1 by omega]
    rw [pow_succ]
  rw [pow,mul_right_comm] at eq
  exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < q) eq

end CoordinateCube
