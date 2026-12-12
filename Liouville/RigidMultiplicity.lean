import Liouville.RigidRealize
import Liouville.StrongClosurePaths

namespace Liouville.Tower.Priming
open Finset ClusterPack
open scoped Classical
noncomputable section
variable {G I : Type} [Group G] {Γ : Subgroup G} {h z : ℕ} {P : Subgroup (ℝ → G)}
  {A B d r K H J u n m N k Y : ℕ} {L C p b : ℝ} {D : Network ℝ I G} {X : State D P Γ}
  {R : Layer Γ h z} {Q : Finset ℕ} {bad : ℝ → Finset ℕ}
  {coord : G → Fin k → ℝ}

theorem multiplicity (geo : Window X.A.verts Q p Y) (bound : C ≤ H*p)
    {S : Finset Point} (hc : Clique (Closure.rel X Q coord N b p L C) S) :
    Multiplicity S (2*H+1) := by
  intro q
  let T := S.filter (fun w => w.2 = q)
  by_cases hT : T.Nonempty
  · obtain ⟨x,hx⟩ := hT
    have hr (y : Point) (hy : y ∈ T) := hc x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
    have ht : (T.image Prod.snd) ⊆ {q} := by
      intro s hs
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hs
      exact mem_singleton.mpr (mem_filter.mp hw).2
    have hs : T ⊆ X.A.verts ×ˢ Q := fun y hy => (hr y hy).2.1
    have he := (Closure.spread geo bound hs (x:=x) (fun y hy => (hr y hy).2.2.1)).trans
      (Nat.mul_le_mul_right _ (card_le_card ht))
    rwa [card_singleton,one_mul] at he
  change T.card ≤ _
  rw [not_nonempty_iff_eq_empty.mp hT,card_empty]
  exact Nat.zero_le _

end
end Liouville.Tower.Priming
