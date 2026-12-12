import Liouville.RigidConstant
import Liouville.TowerMarch

namespace Liouville.Tower.Priming
open Finset ClusterPack
open scoped Classical
noncomputable section
variable {G V I : Type} [Group G] {Γ : Subgroup G} {h z : ℕ} {P : Subgroup (ℝ → G)}
  {A B d r K C J u n m : ℕ} {L : ℝ} {D : Network V I G} {X : State D P Γ}
  {R : Layer Γ h z} {c : V → ℝ} {Q : Finset ℕ} {bad : V → Finset ℕ}
  {E : Finset (V × ℕ)} {W : V × ℕ → V × ℕ → Prop}

def safe (Q : Finset ℕ) (bad : V → Finset ℕ) (r : ℕ) (x : V) (s : ℕ) :=
  s ∈ Q \ bad x ∧ s ≠ r

theorem safe.good (hp : ∀ p ∈ Q, Nat.Prime p) (hr : r ∈ Q) {x : V} {s : ℕ}
    (hg : safe Q bad r x s) : 0 < s ∧ s.Coprime r := by
  have hs := hp s (mem_sdiff.mp hg.1).1
  exact ⟨hs.pos,(Nat.coprime_primes hs (hp _ hr)).mpr hg.2⟩

def Multiplicity (U : Finset (V × ℕ)) (C : ℕ) :=
  ∀ s : ℕ, (U.filter (fun w => w.2 = s)).card ≤ C

theorem few (x y : V) {U : Finset (V × ℕ)} (hf : Multiplicity U C)
    (hp : ∀ w ∈ U, w.2 ∈ Q) (hb : ∀ v, (bad v).card ≤ K)
    (hu : (2*K+1)*C < u) :
    (U.filter (fun w => ¬ (safe Q bad r x w.2 ∧ safe Q bad r y w.2))).card < u := by
  let S := insert r (bad x ∪ bad y)
  have he : S.card ≤ 2*K+1 :=
    (card_insert_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
      ((Nat.add_le_add (hb x) (hb y)).trans (by omega))) _)
  have hc : (U.filter (fun w => w.2 ∈ S)).card ≤ (2*K+1)*C := by
    rw [← sum_card_fiberwise_eq_card_filter U S Prod.snd]
    exact (sum_le_card_nsmul _ _ C (fun s _ => hf s)).trans (Nat.mul_le_mul_right C he)
  refine (card_le_card ?_).trans_lt (hc.trans_lt hu)
  intro w hw
  obtain ⟨hw,hn⟩ := mem_filter.mp hw
  refine mem_filter.mpr ⟨hw,?_⟩
  by_contra hh
  simp only [S,mem_insert,mem_union,not_or] at hh
  exact hn ⟨⟨mem_sdiff.mpr ⟨hp w hw,hh.2.1⟩,hh.1⟩,⟨mem_sdiff.mpr ⟨hp w hw,hh.2.2⟩,hh.1⟩⟩

end
end Liouville.Tower.Priming
