import Liouville.TwistMean
namespace Liouville.Sliding
open Finset Filter Topology Fit
noncomputable section

def PeriodicRows (q : ℕ) (F : Set Row) :=
  ∀ f ∈ F, (∀ i, |f i| ≤ 1) ∧ ∀ i j, i % q = j % q → f i = f j

def dc {q : ℕ} (a : Fin q) : Tone q := ⟨a,0,0⟩

theorem periodic_resonance {F : Set Row} {q H x : ℕ} {η : ℝ} (hq : 0 < q)
    (he : 0 < η) (hp : PeriodicRows q F) (h : Hit F H η x) :
    Resonance (@dc q) H x 1 η := by
  classical
  obtain ⟨f,hf,hc⟩ := h
  obtain ⟨hu,hr⟩ := hp f hf
  let a : ℕ → Fin q := fun i => ⟨(x+1+i)%q,Nat.mod_lt _ hq⟩
  let idx : Fin q → ℕ := fun j => if h : ∃ i, a i = j then h.choose else 0
  refine ⟨f,fun j _ => f (idx j),hc,fun j => ?_,fun i _ => ?_⟩
  · simpa [variationCost] using hu (idx j)
  rw [sum_eq_single (a i)]
  · have hi : ∃ t, a t = a i := ⟨i,rfl⟩
    have ha : a (idx (a i)) = a i := by simpa [idx,hi] using hi.choose_spec
    have hm : Nat.ModEq q (x+1+idx (a i)) (x+1+i) := congrArg Fin.val ha
    have hf' := hr _ _ (Nat.ModEq.add_left_cancel' (x+1) hm)
    dsimp only
    rw [hf']
    simp [dc,Tone.value,a]
    positivity
  · intro j _ hj
    have hn : (x+1+i)%q ≠ j.val := fun h => hj (Fin.ext h.symm)
    simp [dc,Tone.value,hn]
  simp

theorem TwistMean.periodic (h : TwistMean) {F : Set Row} {q : ℕ} (hq : 0 < q)
    (hp : PeriodicRows q F) : Few F := by
  intro A η δ he hd
  let B : Parameters := ⟨q,q,0,1,η,δ,hq,hq,one_pos,he,hd⟩
  filter_upwards [h.exclude B A] with n hn
  intro S hs hr
  by_contra! hu
  exact hn ⟨@dc q,S,fun j => by simp [Tone.allowed,dc,B],hs,hu,
    fun x hx => periodic_resonance hq he hp (hr x hx)⟩

end
end Liouville.Sliding
