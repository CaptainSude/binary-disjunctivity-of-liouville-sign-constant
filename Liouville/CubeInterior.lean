import Liouville.PhysicalResidue
namespace Liouville.Interval
open Finset
noncomputable section
variable {d L : ℕ}

def packBox (x : ℤ) (h : Fin d → ℤ)
    (hv : ∀ A : Vertex d, 0 ≤ linearTerm A x h ∧ linearTerm A x h < L) : Box d L :=
  have hx : 0 ≤ x ∧ x < L := by simpa [linearTerm] using hv ∅
  have hh (i : Fin d) : h i ∈ Set.Icc (-(L:ℤ)) (L:ℤ) := by
    have ht : 0 ≤ x + h i ∧ x + h i < L := by simpa [linearTerm] using hv {i}
    exact ⟨by omega,by omega⟩
  ⟨(⟨x.toNat,by omega⟩,fun i => ⟨h i,hh i⟩),by
    intro A
    simpa only [point,Int.toNat_of_nonneg hx.1,linearTerm] using hv A⟩

theorem pack_inj {x y : ℤ} {h k : Fin d → ℤ} {hx hy}
    (he : packBox (L := L) x h hx = packBox y k hy) : x = y ∧ h = k := by
  have h1 : x.toNat = y.toNat := congrArg (fun b => b.val.1.val) he
  have h2 : 0 ≤ x := by simpa [linearTerm] using (hx ∅).1
  have h3 : 0 ≤ y := by simpa [linearTerm] using (hy ∅).1
  exact ⟨by omega,funext fun i => congrArg (fun b => (b.val.2 i).val) he⟩

def interior (d L E : ℕ) : Finset (Box d L) := by
  classical
  exact univ.filter fun b => ∀ A, E ≤ (atV b A).val

theorem interior_lower {E : ℕ} (b : ↥(interior d L E)) (A : Vertex d) :
    (E:ℤ) ≤ point b.val.val.1 b.val.val.2 A := by
  rw [← atV_cast]
  unfold interior at *
  exact_mod_cast (mem_filter.mp b.property).2 A

def edgeFactor (d : ℕ) := 2^d * cost d

theorem interior_loss (d L E : ℕ) (hl : 0 < L) :
    Fintype.card (Box d L) * L ≤ (interior d L E).card * L +
      edgeFactor d * E * Fintype.card (Box d L) := by
  classical
  let B := fun A : Vertex d => univ.filter fun b : Box d L => (atV b A).val < E
  have hb (A : Vertex d) : (B A).card ≤ E * Fintype.card (Dir d L) := by
    let e : B A → Fin E × Dir d L := fun b =>
      (⟨(atV b.val A).val,(mem_filter.mp b.property).2⟩,b.val.val.2)
    have he : Function.Injective e := by
      intro b c h
      exact Subtype.ext (recover A (Prod.ext (Fin.ext (congrArg (Fin.val (n := E)) (Prod.mk.inj h).1))
        (Prod.mk.inj h).2))
    simpa using Fintype.card_le_of_injective e he
  have hs : univ ⊆ interior d L E ∪ univ.biUnion B := by
    intro b _
    by_cases h : ∀ A, E ≤ (atV b A).val
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
    push Not at h
    obtain ⟨A,ha⟩ := h
    exact mem_union_right _ (mem_biUnion.mpr ⟨A,mem_univ _,mem_filter.mpr ⟨mem_univ _,ha⟩⟩)
  have ht := (card_le_card hs).trans (card_union_le _ _)
  rw [card_univ] at ht
  have hu : (univ.biUnion B).card ≤ 2^d * (E * Fintype.card (Dir d L)) := by
    apply card_biUnion_le.trans
    apply (sum_le_sum (fun A _ => hb A)).trans_eq
    simp [Vertex]
  apply (Nat.mul_le_mul_right L ht).trans
  rw [add_mul]
  apply Nat.add_le_add_left
  apply (Nat.mul_le_mul_right L hu).trans
  calc
    _ = 2^d * E * (Fintype.card (Dir d L) * L) := by ring
    _ ≤ 2^d * E * (cost d * Fintype.card (Box d L)) := Nat.mul_le_mul_left _ (count_ratio d hl)
    _ = _ := by unfold edgeFactor; ring

end
end Liouville.Interval
