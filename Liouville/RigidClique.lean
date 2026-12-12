import Liouville.RigidFanPool

namespace Liouville.Tower.Priming
open Finset ClusterPack
open scoped Classical
noncomputable section
variable {G V I : Type} [Group G] {Γ : Subgroup G} {h z : ℕ} {P : Subgroup (ℝ → G)}
  {A B d r K C J u n m : ℕ} {L : ℝ} {D : Network V I G} {X : State D P Γ}
  {R : Layer Γ h z} {c : V → ℝ} {Q : Finset ℕ} {bad : V → Finset ℕ}
  {E : Finset (V × ℕ)} {W : V × ℕ → V × ℕ → Prop}

variable (A₀ : Schedule X Q J u n m)

def pool (E : Finset (V × ℕ)) (r : ℕ) (x : V) :=
  if (x,r) ∈ E then ∅ else A₀.pool r x

theorem covered (x : V) (hx : (x,r) ∉ E) : A₀.pool r x ⊆ pool A₀ E r x := by
  simp [pool,hx]

theorem through_mem {α : Type} {Z : Finset α} {W : α → α → Prop} {a b : α}
    (h : b ∈ through (allLarge Z W u) a) : a ∈ through (allLarge Z W u) a ∧ b ∈ Z := by
  obtain ⟨B,hb,he⟩ := mem_biUnion.mp h
  obtain ⟨ht,hv⟩ := mem_filter.mp hb
  exact ⟨Rooted.subset ht hv hv,(mem_allLarge.mp ht).1 he⟩

theorem pool_mem {x : V} {w : V × ℕ} (hw : w ∈ pool A₀ E r x) :
    (x,r) ∉ E ∧ (x,r) ∈ A₀.pool r x ∧ w ∈ A₀.pool r x ∧ w ∈ X.A.verts ×ˢ Q := by
  by_cases hx : (x,r) ∈ E
  · simp [pool,hx] at hw
  rw [pool,if_neg hx] at hw
  exact ⟨hx,(through_mem hw).1,hw,(through_mem hw).2⟩

def Uniform (E : Finset (V × ℕ)) (W : V × ℕ → V × ℕ → Prop) (C r : ℕ) :=
  ∀ x, (x,r) ∉ E → Clique W (A₀.pool r x) ∧ Multiplicity (A₀.pool r x) C

variable {A₀} (hc : Uniform A₀ E W C r)

include hc in
theorem Uniform.at_root {x : V} {w : V × ℕ} (hw : w ∈ pool A₀ E r x) : W (x,r) w := by
  obtain ⟨he,hx,hv,_⟩ := pool_mem A₀ hw
  exact (hc x he).1 _ hx w hv

include hc in
theorem Uniform.connected {x : V} {w v : V × ℕ}
    (hw : w ∈ pool A₀ E r x) (hv : v ∈ pool A₀ E r x) : W w v := by
  obtain ⟨he,_,hw,_⟩ := pool_mem A₀ hw
  exact (hc x he).1 _ hw _ (pool_mem A₀ hv).2.2.1

include hc in
theorem Uniform.bound (x : V) : Multiplicity (pool A₀ E r x) C := by
  by_cases hx : (x,r) ∈ E
  · simp [pool,hx,Multiplicity]
  rw [pool,if_neg hx]
  exact (hc x hx).2

end
end Liouville.Tower.Priming
