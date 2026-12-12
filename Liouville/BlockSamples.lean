import Liouville.BlockModel
namespace Liouville.Generated.Basis
open Residues Interval
noncomputable section
variable (P : Basis) (hm : MertensInput) (depth : ℕ → ℕ)

def BlockPlans : Prop :=
  ∀ m : ℕ → ℕ,
    let x := fun a => P.generator depth (4*(a+1)+2) (m a)
    Nonempty (BlockModel P.data.a P.data.W.X
      (fun a => (P.data.A hm).v (P.inc hm (x a))) (fun a => P.data.v (x a)))

theorem plans_of_blocks (h : P.CountableTests hm depth) (p : P.BlockPlans hm depth) :
    P.Plans hm depth h := by
  intro m
  obtain ⟨Z⟩ := p m
  exact ⟨⟨Z.m,Z.tests,Z.S,Z.nested,Z.move hm P.data.pos⟩⟩

end
end Liouville.Generated.Basis
