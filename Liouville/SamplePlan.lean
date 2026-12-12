import Liouville.ReturnPlan
namespace Liouville.Generated.Basis
open Residues
noncomputable section
variable (P : Basis) (hm : MertensInput) (depth : ℕ → ℕ) (h : P.CountableTests hm depth)

def Plans : Prop :=
  ∀ m : ℕ → ℕ,
    let x := fun a => P.generator depth (4*(a+1)+2) (m a)
    Nonempty (ReturnPlan ((P.data.extension hm (P.sampleTiles hm depth h)).generators hm
      (P.data.readings hm)) (fun a => P.inc hm (x a)) (fun a => P.data.v (x a)))

theorem returns_of_plans (p : P.Plans hm depth h) :
    Nonempty (P.SampleReturns hm depth h) := by
  refine ⟨?_⟩
  intro v _ _ _ c hc near R
  have hrep (a : ℕ) : ∃ m, P.inc hm (P.generator depth (4*(a+1)+2) m) = c a := hc a
  have hmrep : ∃ m : ℕ → ℕ, c = fun a => P.inc hm (P.generator depth (4*(a+1)+2) (m a)) :=
    ⟨fun a => Classical.choose (hrep a),funext fun a => (Classical.choose_spec (hrep a)).symm⟩
  let m := Classical.choose hmrep
  have hp : Nonempty (ReturnPlan ((P.data.extension hm (P.sampleTiles hm depth h)).generators hm
      (P.data.readings hm)) c (fun a => P.data.v (P.generator depth (4*(a+1)+2) (m a)))) := by
    rw [Classical.choose_spec hmrep]
    exact p m
  exact (Classical.choice hp).data R near (fun _ => rfl)
    (fun j => P.data.bounded _ (P.generator_mem depth _ (m j)))
    (by rw [Classical.choose_spec hmrep]; exact fun j => P.probe_close hm depth _ (m j))

end
end Liouville.Generated.Basis
