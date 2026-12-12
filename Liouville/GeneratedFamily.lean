import Liouville.FormulaNets
import Liouville.SampleBridge
namespace Liouville.Generated
open Filter Windows Residues
noncomputable section

structure Basis where
  X : ℕ → ℕ
  grows : Tendsto X atTop atTop
  a : ℝ
  pos : 0 < a
  small : 8*a < 1
  g : ℕ → Rows
  bound : ∀ i, Bounded (g i) 1
  short : ∀ i, ShortBlocks a X (g i)
  stride : ∀ i, StrideBlocks a X (g i)

namespace Basis
variable (P : Basis)

theorem covers (x : space P.g) : Covers P.a P.X x.val := by
  obtain ⟨u,hu⟩ := x.property
  rw [← hu]
  exact covers_eval P.g P.bound (fun i => covers_atom (P.short i) (P.stride i)) u

def family : Sample.Family (space P.g) where
  X := P.X
  grows := P.grows
  a := P.a
  pos := P.pos
  small := P.small
  B := ball P.g
  scale := scale_ball P.g P.bound
  seed := ⟨P.g 0,.intro (.atom 0) rfl⟩
  member := P.bound 0
  v := (space P.g).subtype
  bounded _ hx := hx
  short x hx ε he := by
    filter_upwards [P.covers x ε he] with n hn
    simpa using (hn 1 (.inl rfl)).unit (fun t => hx n (1*t))
  stride x hx ε he := by
    filter_upwards [P.covers x ε he] with n hn
    exact fun i => (hn i.val (.inr ⟨i,rfl⟩)).unit (fun t => hx n (i.val*t))
  seq := seq P.g
  inside := seq_mem P.g
  approx x hx δ hd := by
    obtain ⟨i,hi⟩ := uniform P.g P.bound x hx δ hd
    exact ⟨i,Eventually.of_forall hi⟩

def data := P.family.data P.family.chosen

def cut (x : space P.g) : space P.g := ⟨_,clip_mem P.g x.property⟩

theorem cut_mem (x : space P.g) : P.cut x ∈ P.family.B := fun _ _ => clip_bound _

theorem clips (x : space P.g) :
    ∃ y ∈ P.family.B, P.family.v y = fun n t => unitClip (P.family.v x n t) :=
  ⟨P.cut x,P.cut_mem x,rfl⟩

end Basis
end
end Liouville.Generated
