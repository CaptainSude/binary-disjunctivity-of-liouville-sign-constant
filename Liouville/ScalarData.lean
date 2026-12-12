import Liouville.SliceMask
namespace Liouville
open Filter Topology Residues Windows
open scoped RealInnerProductSpace
noncomputable section

structure ScalarData (V : Type) [AddCommGroup V] [Module ℝ V] where
  W : Windows
  grows : Tendsto W.X atTop atTop
  a : ℝ
  pos : 0 < a
  small : 8*a < 1
  B : Set V
  scale : ∀ x : V, ∃ r : ℝ, ∃ y ∈ B, x = r • y
  seed : V
  member : seed ∈ B
  v : V →ₗ[ℝ] Rows
  bounded : ∀ x ∈ B, ∀ n t, |v x n t| ≤ 1
  short : ∀ x ∈ B, ShortBlocks a W.X (v x)
  stride : ∀ x ∈ B, StrideBlocks a W.X (v x)
  gram_limit : ∀ x y, ∃ q, Tendsto (gram W.X v x y) atTop (𝓝 q)
  ordinary : ∀ x, ∃ c, Tendsto (fun n => meanOn (W.X n) (fun t => sign t * v x n t))
    atTop (𝓝 c)
  slice : ∀ x ∈ B, ∀ j, ∃ l, Tendsto (fun n => conditional a j (W.X n)
    (fun t => sign t * v x n t)) atTop (𝓝 l)
  normR : ∀ x ∈ B, ∀ j, ∃ c, Tendsto (fun n => conditional a (j+1) (W.X n)
    (fun t => lowerOp a (W.X n) j (v x n) t ^ 2)) atTop (𝓝 c)
  joint : ∀ x ∈ B, ∀ y ∈ B, ∃ b, Tendsto (fun n => mixedMean a (W.X n) (v x n) (v y n))
    atTop (𝓝 b)

namespace ScalarData
variable {V : Type} [AddCommGroup V] [Module ℝ V] (D : ScalarData V)

def lift (f : V →ₗ[ℝ] Rows) (hf : ∀ x ∈ D.B, f x ∈ D.W.rows) : V →ₗ[ℝ] D.W.rows :=
  f.codRestrict D.W.rows (by
    intro x
    obtain ⟨r,y,hy,rfl⟩ := D.scale x
    rw [map_smul]
    exact D.W.rows.smul_mem r (hf y hy))

theorem jlimit (hm : MertensInput) {x : V} (hx : x ∈ D.B) (j : ℕ) :
    ∃ c, Tendsto (fun n => conditional D.a (j+1) (D.W.X n)
      (fun t => D.v x n t ^ 2)) atTop (𝓝 c) := by
  obtain ⟨c,hc⟩ := D.gram_limit x x
  refine ⟨c,?_⟩
  simp only [sq]
  exact (D.short x hx).pair (D.short x hx) hm D.pos D.small D.grows
    (D.bounded x hx) (D.bounded x hx) (j+1) hc

def J (hm : MertensInput) (j : ℕ) :=
  D.lift ((D.W.mask D.a (j+1)).comp D.v) fun x hx =>
    D.W.mask_mem D.a (j+1) (D.v x) (D.jlimit hm hx j).choose_spec

def R (j : ℕ) :=
  D.lift ((D.W.mask D.a (j+1)).comp ((D.W.divided D.a j).comp D.v)) fun x hx =>
    D.W.mask_mem D.a (j+1) (D.W.divided D.a j (D.v x)) (D.normR x hx j).choose_spec

def s (hm : MertensInput) (j : ℕ) : D.W.rows :=
  ⟨_,D.W.mask_mem D.a (j+1) (fun _ => sign)
    (D.W.sign_square D.a (j+1) hm D.pos D.small D.grows)⟩

theorem sq_read {j : ℕ} {f : Rows} (z : D.W.rows) (hz : z.val = D.W.mask D.a j f)
    {c : ℝ} (h : Tendsto (fun n => conditional D.a j (D.W.X n)
      (fun t => f n t ^ 2)) atTop (𝓝 c)) : ‖D.W.space.inc z‖^2 = c := by
  rw [← real_inner_self_eq_norm_sq]
  apply D.W.inner_limit
  apply h.congr
  intro n
  unfold Windows.pair
  rw [hz,D.W.mask_product]
  simp only [sq]

theorem cross_read {j : ℕ} {f g : Rows} (z w : D.W.rows)
    (hz : z.val = D.W.mask D.a j f) (hw : w.val = D.W.mask D.a j g)
    {c : ℝ} (h : Tendsto (fun n => conditional D.a j (D.W.X n)
      (fun t => f n t*g n t)) atTop (𝓝 c)) :
    ⟪D.W.space.inc z,D.W.space.inc w⟫ = c := by
  apply D.W.inner_limit
  apply h.congr
  intro n
  unfold Windows.pair
  rw [hz,hw,D.W.mask_product]

def slices (hm : MertensInput) : SliceData V D.W.space.H where
  X := D.W.X
  grows := D.grows
  large := D.W.large
  a := D.a
  pos := D.pos
  small := D.small
  B := D.B
  scale := D.scale
  seed := D.seed
  member := D.member
  v := D.v
  bounded := D.bounded
  short := D.short
  stride := D.stride
  q x y := (D.gram_limit x y).choose
  gram_limit x y := (D.gram_limit x y).choose_spec
  corr x := (D.ordinary x).choose
  ordinary x := (D.ordinary x).choose_spec
  J j := D.W.space.inc.comp (D.J hm j)
  R j := D.W.space.inc.comp (D.R j)
  s j := D.W.space.inc (D.s hm j)
  unit j := by
    have h := D.sq_read (j := j+1) (f := fun _ => sign) (D.s hm j) rfl
      (D.W.sign_square D.a (j+1) hm D.pos D.small D.grows)
    nlinarith [norm_nonneg (D.W.space.inc (D.s hm j))]
  slice := D.slice
  normJ x hx j := by
    obtain ⟨c,h⟩ := D.jlimit hm hx j
    rw [LinearMap.comp_apply,D.sq_read (j := j+1) (f := D.v x) (D.J hm j x) rfl h]
    exact h
  normR x hx j := by
    obtain ⟨c,h⟩ := D.normR x hx j
    rw [LinearMap.comp_apply,D.sq_read (j := j+1) (f := D.W.divided D.a j (D.v x)) (D.R j x) rfl h]
    exact h
  signJ x hx j := by
    obtain ⟨c,h⟩ := D.slice x hx (j+1)
    rw [LinearMap.comp_apply,D.cross_read (j := j+1) (f := fun _ => sign) (g := D.v x)
      (D.s hm j) (D.J hm j x) rfl rfl h]
    exact h
  signR x hx j := by
    obtain ⟨c,h⟩ := D.slice x hx j
    have he := lower_sign_limit hm D.pos D.small D.grows (D.bounded x hx) h
    rw [LinearMap.comp_apply,D.cross_read (j := j+1) (f := fun _ => sign)
      (g := D.W.divided D.a j (D.v x)) (D.s hm j) (D.R j x) rfl rfl he]
    exact he
  joint := D.joint
  pairing x hx y hy j := by
    obtain ⟨b,h⟩ := D.joint x hx y hy
    have he := mixed_limit hm D.pos D.small D.grows j (D.bounded x hx)
      (D.bounded y hy) (D.short x hx) (D.stride y hy) h
    rw [LinearMap.comp_apply,LinearMap.comp_apply,D.cross_read (j := j+1)
      (f := D.W.divided D.a j (D.v x)) (g := D.v y) (D.R j x) (D.J hm j y) rfl rfl he]
    exact he

end ScalarData
end
end Liouville
