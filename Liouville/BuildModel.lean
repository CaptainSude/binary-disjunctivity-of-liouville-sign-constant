import Liouville.LimitSlices
import Liouville.ArrayGenerators
namespace Liouville.SliceData
open Filter Topology Residues
open scoped RealInnerProductSpace
noncomputable section
variable {V E : Type} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] (D : SliceData V E)

structure Operators where
  J : ℕ → D.S.H →L[ℝ] E
  R : ℕ → D.S.H →L[ℝ] E
  U : D.S.H →L[ℝ] D.S.H
  jread : ∀ j x, J j (D.S.inc x) = D.J j x
  rread : ∀ j x, R j (D.S.inc x) = D.R j x
  uread : ∀ x y, ⟪U (D.S.inc x),D.S.inc y⟫ = ⟪D.R 0 x,D.J 0 y⟫

def operators [CompleteSpace E] (hm : MertensInput) : D.Operators := by
  have hj (j : ℕ) := (D.S.extend (D.J j) 1 (fun x => by rw [one_mul,D.iso hm])).exists
  have hr (j : ℕ) := (D.S.extend (D.R j) 1 (fun x => by rw [one_mul]; exact D.contraction hm j x)).exists
  choose J hJ using hj
  choose R hR using hr
  have hi (x : D.S.H) : ‖J 0 x‖ = ‖x‖ := by
    refine D.S.dense.induction_on x (isClosed_eq (J 0).continuous.norm continuous_norm) ?_
    intro y
    rw [hJ,D.iso hm]
  let T := (pullback_iso (J 0) hi).choose
  have ht : ∀ u x, ⟪T u,x⟫ = ⟪u,J 0 x⟫ := (pullback_iso (J 0) hi).choose_spec
  refine ⟨J,R,T.comp (R 0),hJ,hR,?_⟩
  intro x y
  rw [ContinuousLinearMap.comp_apply,ht,hJ,hR]

variable (O : D.Operators)

def model (hm : MertensInput) (O : D.Operators) : ArrayModel D.S.H E where
  X := D.X
  grows := D.grows
  a := D.a
  pos := D.pos
  small := D.small
  G := D.S.inc '' D.B
  dense := D.S.scaled_dense D.scale
  v x := D.v (D.reps.pick x)
  bounded _ hx := D.bounded _ (D.reps.good _ hx)
  short _ hx := D.short _ (D.reps.good _ hx)
  stride _ hx := D.stride _ (D.reps.good _ hx)
  L j := (innerSL ℝ (D.s j)).comp (O.R j)
  J := O.J
  R := O.R
  U := O.U
  signVector := D.s
  unit := D.unit
  norm x hx := by
    have h := D.norm (D.reps.pick x)
    rw [D.reps.right x hx] at h
    exact h
  slice x hx j := by
    have hb := D.reps.good x hx
    obtain ⟨l,hl⟩ := D.slice _ hb j
    have he := tendsto_nhds_unique (D.signR _ hb j)
      (lower_sign_limit hm D.pos D.small D.grows (D.bounded _ hb) hl)
    rw [← he,← O.rread,D.reps.right x hx] at hl
    exact hl
  normJ x hx j := by
    have h := D.normJ _ (D.reps.good x hx) j
    rw [← O.jread,D.reps.right x hx] at h
    exact h
  normR x hx j := by
    have h := D.normR _ (D.reps.good x hx) j
    rw [← O.rread,D.reps.right x hx] at h
    exact h
  signJ x hx j := by
    have h := D.signJ _ (D.reps.good x hx) j
    rw [← O.jread,D.reps.right x hx] at h
    exact h
  signR x hx j := by
    have h := D.signR _ (D.reps.good x hx) j
    rw [← O.rread,D.reps.right x hx] at h
    exact h
  joint x hx y hy := by
    have h₁ := D.reps.good x hx
    have h₂ := D.reps.good y hy
    obtain ⟨b,hb⟩ := D.joint _ h₁ _ h₂
    have he := tendsto_nhds_unique (D.pairing _ h₁ _ h₂ 0)
      (mixed_limit hm D.pos D.small D.grows 0 (D.bounded _ h₁) (D.bounded _ h₂)
        (D.short _ h₁) (D.stride _ h₂) hb)
    rw [← O.uread,D.reps.right x hx,D.reps.right y hy] at he
    rw [he,neg_neg]
    exact hb
  pairing x hx y hy j := by
    have h := D.pairing _ (D.reps.good x hx) _ (D.reps.good y hy) j
    rw [← O.rread,← O.jread,D.reps.right x hx,D.reps.right y hy] at h
    exact h

theorem seed_read (hm : MertensInput) :
    (D.model hm O).v (D.S.inc D.seed) = D.v D.seed := congrArg D.v D.reps.fixed

def ordinaryData (hm : MertensInput) {A : Set D.S.H} (ha : A ⊆ closure (D.S.inc '' D.B)) :
    (D.model hm O).OrdinaryData A := by
  have h := D.S.correlation D.large D.gram_limit D.corr D.ordinary
  let L := h.choose
  have hl : ∀ x, L (D.S.inc x) = D.corr x := h.choose_spec.1
  refine ⟨D.large,ha,L.toLinearMap,h.choose_spec.2,?_,?_⟩
  · intro x hx
    have hc := D.ordinary (D.reps.pick x)
    rw [← hl,D.reps.right x hx] at hc
    exact hc
  · intro x hx y hy
    have hd := D.S.distance D.gram_limit (D.reps.pick x) (D.reps.pick y)
    rw [D.reps.right x hx,D.reps.right y hy] at hd
    exact hd

end
end Liouville.SliceData
