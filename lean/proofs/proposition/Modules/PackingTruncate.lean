import FacePacking

namespace CoordinatePacking

open Finset Set
open scoped Classical

theorem truncate_count {q d r a m : ℕ} (am : a ≤ m) :
    (exactMatch q d r m).ncard ≤ (exactMatch q d r a).ncard *
      (allFaces q d r).card.choose (m-a) := by
  let X := ↥(exactMatch q d r m)
  let Y := ↥(exactMatch q d r a)
  let Z := ↥{R : Set (Set (Point q d)) | R ⊆ (↑(allFaces q d r) : Set _) ∧ R.ncard = m-a}
  have pick (P : X) : ∃ Q ⊆ P.1, Q.ncard = a :=
    Set.exists_subset_card_eq (P.2.2.2.symm ▸ am)
  let choice (P : X) := Classical.choose (pick P)
  have sub (P : X) : choice P ⊆ P.1 := (Classical.choose_spec (pick P)).1
  have size (P : X) : (choice P).ncard = a := (Classical.choose_spec (pick P)).2
  let f (P : X) : Y × Z :=
    (⟨choice P,fun C hc => P.2.1 C (sub P hc),P.2.2.1.mono (sub P),size P⟩,
     ⟨P.1 \ choice P,fun C hc => faces_mem.mpr (P.2.1 C hc.1),by
      rw [Set.ncard_sdiff (sub P),size P,P.2.2.2]⟩)
  have inj : Function.Injective f := by
    intro P Q eq
    have c := congrArg (fun y : Y × Z => y.1.1) eq
    have f := congrArg (fun y : Y × Z => y.2.1) eq
    apply Subtype.ext
    change choice P = choice Q at c
    change P.1 \ choice P = Q.1 \ choice Q at f
    calc
      P.1 = (P.1 \ choice P) ∪ choice P := (Set.sdiff_union_of_subset (sub P)).symm
      _ = (Q.1 \ choice Q) ∪ choice Q := by rw [f,c]
      _ = Q.1 := Set.sdiff_union_of_subset (sub Q)
  have h := Fintype.card_le_of_injective f inj
  rw [Fintype.card_prod] at h
  unfold X Y Z at h
  rw [Set.fintypeCard_eq_ncard,Set.fintypeCard_eq_ncard,Set.fintypeCard_eq_ncard,
    Set.ncard_powerset_ncard (Set.toFinite _) (m-a),Set.ncard_coe_finset] at h
  exact h

end CoordinatePacking
