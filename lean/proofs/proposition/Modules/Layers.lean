import Target

namespace CubeLayers

open Set Finset
open scoped Classical

variable {q : ℕ}

abbrev V (q : ℕ) := GKWPoint q

def layer {k r : ℕ} (B : Set (V q k)) (y : V q r) : Set (V q (k+r)) :=
  {z | ((Fin.appendEquiv k r).symm z).1 ∈ B ∧ ((Fin.appendEquiv k r).symm z).2 = y}

def column {k r : ℕ} (x : V q k) : Set (V q (k+r)) :=
  {z | ((Fin.appendEquiv k r).symm z).1 = x}

theorem append_layer {k r : ℕ} (B : Set (V q k)) (x : V q k) (y v : V q r) :
    Fin.append x y ∈ layer B v ↔ x ∈ B ∧ y = v := by
  change ((Fin.appendEquiv k r).symm ((Fin.appendEquiv k r) (x,y))).1 ∈ B ∧
    ((Fin.appendEquiv k r).symm ((Fin.appendEquiv k r) (x,y))).2 = v ↔ _
  rw [Equiv.symm_apply_apply]

theorem append_column {k r : ℕ} (x u : V q k) (y : V q r) :
    Fin.append x y ∈ column u ↔ x = u := by
  change ((Fin.appendEquiv k r).symm ((Fin.appendEquiv k r) (x,y))).1 = u ↔ _
  rw [Equiv.symm_apply_apply]

theorem append_eq {k r : ℕ} (z : V q (k+r)) :
    Fin.append ((Fin.appendEquiv k r).symm z).1 ((Fin.appendEquiv k r).symm z).2 = z := by
  exact (Fin.appendEquiv k r).apply_symm_apply z

theorem layer_cube {k r j : ℕ} {B : Set (V q k)} (hB : gkwCube B j) (v : V q r) :
    gkwCube (layer B v) j := by
  obtain ⟨S,a,sz,rfl⟩ := hB
  refine ⟨S.map (Fin.castAddEmb r),Fin.append a v,by simp [sz],?_⟩
  ext z
  obtain ⟨⟨x,y⟩,rfl⟩ := (Fin.appendEquiv k r).surjective z
  change Fin.append x y ∈ layer _ v ↔
    ∀ i, i ∉ S.map (Fin.castAddEmb r) → Fin.append x y i = Fin.append a v i
  rw [append_layer]
  constructor
  · rintro ⟨hx,rfl⟩ j hj
    induction j using Fin.addCases with
    | left j =>
      rw [Fin.append_left,Fin.append_left]
      exact hx j (fun h => hj (Finset.mem_map.mpr ⟨j,h,rfl⟩))
    | right j => simp
  · intro h
    refine ⟨fun i hi => ?_, funext (fun i => ?_)⟩
    · have notFree : Fin.castAdd r i ∉ S.map (Fin.castAddEmb r) := by
        intro f
        obtain ⟨j,hj,eq⟩ := Finset.mem_map.mp f
        exact hi (((Fin.castAddEmb r).injective eq) ▸ hj)
      simpa using h (Fin.castAdd r i) notFree
    · have notFree : Fin.natAdd k i ∉ S.map (Fin.castAddEmb r) := by
        intro f
        obtain ⟨j,_,eq⟩ := Finset.mem_map.mp f
        have vals := congrArg Fin.val eq
        change j.val = k + i.val at vals
        omega
      simpa using h (Fin.natAdd k i) notFree


end CubeLayers
