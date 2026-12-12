import Liouville.CoeffTransport
namespace Liouville.Coeff
open Finset Tower Filter Topology Residues.Cyclic Polynomial
noncomputable section
open scoped Classical
variable {I G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
  {M : Model P Γ} {A : M.Sequence I} {E U : ℕ → Finset I} {R Y : ℕ → ℕ}
  {b B j c d h z : ℕ} {δ : ℝ} {α : Type} {V W : ℕ → Finset α}
variable {x r : Fin h → Field ℝ} {l g : Fin h → Field I}
variable {J : Fin z → Fin h → Fin h → ℝ}
  {y s : Fin z → Field ℝ} {k f : Fin z → Field I}


theorem Coupled.central (t : Coupled A E R d b J x l g y k f)
    (hr : Reduced A U R d c x r l g) (hu : Many A U δ)
    (hs : ∀ᶠ i in atTop, U i ⊆ E i)
    (hB : 0 < B) (hJ : ∀ v u w, Near B 0 (J v u w)) :
    Split A U R (d+d) (b*(B*(c*c))*(B*(b*c))) (vertical J x r y)
      (centralError A J (x-r) l (adjusted A g r) k) (transported A J r g f) := by
  have hx := fun u => (t.base.degree u).mono (ends_mono hs A)
  have hl := fun u => (t.base.error u).mono hs
  have hd := fun u => ((hr.bound u).dst hu)
  have hc := hr.den
  have hb := t.base.den
  refine ⟨by positivity,?_,?_,?_,?_,fun v => (t.transport r v).mono hs⟩
  · intro v
    exact (((t.degree v).mono (ends_mono hs A)).weaken (Nat.le_add_right d d)).sub
      (Level.crossTerm _ hx hr.degR)
  · intro v
    have h₁ : Level U (d+d) (crossTerm (J v) (dst A ∘ r) (adjusted A g r)) :=
      Level.crossTerm _ (fun u => (hr.degR u).dst)
        (fun u => (hr.constant u).weaken (Nat.zero_le d))
    have h₂ : Level U (d+d) (crossTerm (J v) g (src A ∘ r)) :=
      Level.crossTerm _ (fun u => (t.base.correction u).mono hs) (fun u => (hr.degR u).src)
    exact ((((t.correction v).mono hs).weaken (Nat.le_add_right d d)).add h₁).sub h₂
  · intro v
    have h₁ : Fixed (B*(c*c)) U (crossTerm (J v) (dst A ∘ r) (adjusted A g r)) :=
      Fixed.crossTerm (hJ v) (fun u => (hr.fixedR u).dst) hr.fixed
    have h₂ : Fixed (B*(b*c)) U (crossTerm (J v) g (src A ∘ r)) :=
      Fixed.crossTerm (hJ v) (fun u => (t.base.fixed u).mono hs) (fun u => (hr.fixedR u).src)
    have h₃ := (((t.fixed v).mono hs).multiple (dvd_mul_right b (B*(c*c)))).add
      (h₁.multiple (dvd_mul_left _ b))
    exact (h₃.multiple (dvd_mul_right _ _)).sub (h₂.multiple (dvd_mul_left _ _))
  · intro v
    have h₁ : Controlled A.Y R U (crossTerm (J v) l (dst A ∘ (x-r))) :=
      Controlled.crossTerm _ hl hd A.grows
    have h₂ : Controlled A.Y R U (crossTerm (J v) (l + dst A ∘ (x-r)) (adjusted A g r)) :=
      Controlled.crossTerm _ (fun u => (hl u).add (hd u) A.grows) hr.size A.grows
    exact (((t.error v).mono hs).add h₁ A.grows).add h₂ A.grows

theorem Coupled.remove (t : Coupled A E R d b J x l g y k f)
    (pnt : PrimeAsymptotics) (hp : LinearInput) (hE : Many A E δ) (hR : Huge A.Y R)
    (hB : 0 < B) (hJ : ∀ v u w, Near B 0 (J v u w)) :
    ∃ U δ' c c' r s, Many A U δ' ∧ (∀ᶠ i in atTop, U i ⊆ E i) ∧
      Reduced A U R d c x r l g ∧
      Reduced A U R (d+d) c' (vertical J x r y) s
        (centralError A J (x-r) l (adjusted A g r) k) (transported A J r g f) := by
  obtain ⟨U,δ₁,c,r,hu,hs,hr⟩ := t.base.remove pnt hp hE hR
  obtain ⟨V,δ₂,c',s,hv,ht,hf⟩ := (t.central hr hu hs hB hJ).remove pnt hp hu hR
  exact ⟨V,δ₂,c,c',r,s,hv,(ht.and hs).mono fun _ hi => hi.1.trans hi.2,hr.mono ht,hf⟩
end
end Liouville.Coeff
