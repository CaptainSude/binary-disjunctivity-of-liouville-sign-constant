import Liouville.ShiftMixing
namespace Liouville.Collision
open Finset
noncomputable section

def CompatibleColors (A : Mesh) (b D C : ℕ) :=
  ∃ (key : Fin A.V → Fin b → ℤ) (model : Fin D → Fin A.V → Fin b → ℝ),
    Function.Injective key ∧ ∀ e ∈ A.pairs, ∃ k, ∀ j,
      |(key e.2 j:ℝ) - model k e.1 j| ≤ C

abbrev ColorCode (b D C : ℕ) := Fin D × (Fin b → Fin (2*C+1))

theorem color_offset {x : ℝ} {z : ℤ} {C : ℕ} (h : |(z:ℝ)-x| ≤ C) :
    ∃ i : Fin (2*C+1), z = ⌊x⌋ + (i.val:ℤ) - C := by
  have hl : ⌊x⌋ - (C:ℤ) ≤ z := by
    apply (Int.cast_le (R := ℝ)).mp
    push_cast
    linarith [(abs_le.mp h).1,Int.floor_le x]
  have hu : z < ⌊x⌋ + (C:ℤ) + 1 := by
    apply (Int.cast_lt (R := ℝ)).mp
    push_cast
    linarith [(abs_le.mp h).2,Int.lt_floor_add_one x]
  exact ⟨⟨(z-⌊x⌋+C).toNat,by omega⟩,by simp only; omega⟩

theorem CompatibleColors.degree {A : Mesh} {b D C : ℕ} (h : CompatibleColors A b D C) :
    A.Neighbors (Fintype.card (ColorCode b D C)) := by
  classical
  obtain ⟨key,model,hi,hc⟩ := h
  let decode := fun (v : Fin A.V) (c : ColorCode b D C) =>
    fun j => ⌊model c.1 v j⌋ + ((c.2 j).val:ℤ) - C
  let chooseColor := fun (v : Fin A.V) (c : ColorCode b D C) =>
    if he : ∃ w, key w = decode v c then he.choose else v
  let f := Fintype.equivFin (ColorCode b D C)
  refine ⟨fun v i => chooseColor v (f.symm i),?_⟩
  intro e he
  obtain ⟨k,hk⟩ := hc e he
  choose t ht using fun j => color_offset (hk j)
  let c : ColorCode b D C := (k,t)
  have hd : key e.2 = decode e.1 c := funext ht
  have hw : ∃ w, key w = decode e.1 c := ⟨_,hd⟩
  refine ⟨f c,?_⟩
  dsimp only
  rw [Equiv.symm_apply_apply]
  unfold chooseColor
  rw [dif_pos hw]
  exact hi (hd.trans hw.choose_spec.symm)

end
end Liouville.Collision
