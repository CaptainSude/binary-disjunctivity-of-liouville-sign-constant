import Liouville.CoeffUniform
import Liouville.CoeffBatch
namespace Liouville.Coeff
open Finset Tower Filter Topology Residues.Cyclic
noncomputable section
open scoped Classical
variable {I G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
  {M : Model P Γ} {A : M.Sequence I} {E U : ℕ → Finset I} {R : ℕ → ℕ}
  {b B j : ℕ} {δ : ℝ}

variable {a : ℕ → ℝ → ℝ}

theorem select_eventually {T : Type} [Nonempty T] {p : ℕ → T → Prop}
    (h : ∀ᶠ i in atTop, ∃ t, p i t) : ∃ f : ℕ → T, ∀ᶠ i in atTop, p i (f i) := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp h
  choose! f hf using hn
  exact ⟨f,eventually_atTop.mpr ⟨n,hf⟩⟩

theorem removal (pnt : PrimeAsymptotics) (hp : LinearInput)
    (hE : Many A E δ) (hR : Huge A.Y R) (hb : 0 < b) (hj : 0 < j)
    (h : Relation A E R b B j a) :
    ∃ U d r, Many A U (δ/2) ∧ (∀ᶠ i in atTop, U i ⊆ E i) ∧
      0 < d ∧ Removed A U R j d a r := by
  obtain ⟨d,B',hd,he⟩ := uniform pnt hp hE hR hb hj h
  obtain ⟨U,hU⟩ := select_eventually he
  have hr : ∀ᶠ i in atTop, ∃ r : ℝ → ℝ, ∀ x ∈ ends A U i,
      Near d 0 (r x) ∧ |a i x-r x| ≤ (A.Y i:ℝ)^B'/(R i:ℝ)^j := by
    filter_upwards [hU] with i hi
    have hv : ∀ x ∈ ends A U i, Near d ((A.Y i:ℝ)^B'/(R i:ℝ)^j) (a i x) := by
      intro x hx
      rcases mem_union.mp hx with hu|hu
      · obtain ⟨e,he,rfl⟩ := mem_image.mp hu
        exact (hi.2.2 e he).1
      obtain ⟨e,he,rfl⟩ := mem_image.mp hu
      exact (hi.2.2 e he).2
    choose! r hr using (fun x hx => split_near hd (hv x hx))
    exact ⟨r,hr⟩
  obtain ⟨r,hr⟩ := select_eventually hr
  exact ⟨U,d,r,⟨half_pos hE.1,(hU.and hE.2).mono fun _ hi =>
    ⟨hi.1.1.trans hi.2.1,hi.1.2.1⟩⟩,hU.mono fun _ hi => hi.1,hd,
    hr.mono fun _ hi x hx => (hi x hx).1,B',hr.mono fun _ hi x hx => (hi x hx).2⟩

theorem remove_all (pnt : PrimeAsymptotics) (hp : LinearInput)
    (hE : Many A E δ) (hR : Huge A.Y R)
    {T : Type} (S : Finset T) (j : T → ℕ) (a : T → ℕ → ℝ → ℝ)
    (h : ∀ t ∈ S, 0 < j t ∧ ∃ b B, 0 < b ∧ Relation A E R b B (j t) (a t)) :
    ∃ V c b, ∃ r : T → ℕ → ℝ → ℝ, Many A V c ∧ (∀ᶠ i in atTop, V i ⊆ E i) ∧
      0 < b ∧ ∀ t ∈ S, Removed A V R (j t) b (a t) (r t) := by
  apply batch S j a hE
  intro t ht U d hu he
  obtain ⟨hj,b,B,hb,ha⟩ := h t ht
  have hv : Relation A U R b B (j t) (a t) :=
    (he.and ha).mono fun _ hi e he => hi.2 e (hi.1 he)
  obtain ⟨V,b,r,hv⟩ := removal pnt hp hu hR hb hj hv
  exact ⟨V,d/2,b,r,hv⟩
end
end Liouville.Coeff
