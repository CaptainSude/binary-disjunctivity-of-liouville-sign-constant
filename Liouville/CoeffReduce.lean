import Liouville.CoeffLayer
import Liouville.CoeffDilate
import Liouville.CoeffPack
import Liouville.CoeffFieldAlgebra
namespace Liouville.Coeff
open Finset Tower Filter Topology Residues.Cyclic Polynomial
noncomputable section
open scoped Classical
variable {I G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
  {M : Model P Γ} {A : M.Sequence I} {E U : ℕ → Finset I} {R Y : ℕ → ℕ}
  {b B j c d h z : ℕ} {δ : ℝ} {α : Type} {V W : ℕ → Finset α}
variable {x r : Fin h → Field ℝ} {l g : Fin h → Field I}


theorem Split.remove (s : Split A E R d b x l g)
    (pnt : PrimeAsymptotics) (hp : LinearInput) (hE : Many A E δ) (hR : Huge A.Y R) :
    ∃ U δ' c r, Many A U δ' ∧ (∀ᶠ i in atTop, U i ⊆ E i) ∧ Reduced A U R d c x r l g := by
  let T := (univ : Finset (Fin h)) ×ˢ Icc 1 d
  have hh : ∀ t ∈ T, 0 < t.2 ∧ ∃ b' B, 0 < b' ∧ Relation A E R b' B t.2 (atOrd (x t.1) t.2) := by
    intro t ht
    obtain ⟨B,hB⟩ := relation_of_split (a:=atOrd (x t.1) t.2)
      (s.fixed t.1 t.2) (s.error t.1 t.2) (by
        rw [← atOrd_change]
        filter_upwards [s.law t.1] with i hi e he
        simp only [atOrd,hi e he,Pi.add_apply,coeff_add])
    exact ⟨(mem_Icc.mp (mem_product.mp ht).2).1,b,B,s.den,hB⟩
  obtain ⟨U,δ',c,w,hu,hs,hc,hw⟩ := remove_all pnt hp hE hR T Prod.snd
    (fun t => atOrd (x t.1) t.2) hh
  have hx (u : Fin h) := (s.degree u).mono (ends_mono hs A)
  have hr (u : Fin h) := pack d (x u) (hx u) (fun j => w (u,j)) hc A.grows
    (R:=R) (fun j hj hd => hw (u,j) (mem_product.mpr
      ⟨mem_univ _,mem_Icc.mpr ⟨hj,hd⟩⟩))
  choose r hl hf hb using hr
  have ha (u : Fin h) : Same U (change A ((x-r) u)) (adjusted A g r u + l u) := by
    have hm := (s.law u).mono hs
    rw [Pi.sub_apply,change,map_sub,map_sub,adjusted,
      show src A (x u) - src A (r u) - (dst A (x u) - dst A (r u)) =
        change A (x u) - change A (r u) by unfold change; abel,
      show g u - change A (r u) + l u = g u + l u - change A (r u) by abel]
    exact hm.sub _
  have hv (u : Fin h) : Controlled A.Y R U (adjusted A g r u) := by
    apply (((hb u).src hu).sub ((hb u).dst hu) A.grows |>.sub
      ((s.error u).mono hs) A.grows).congr
    change Same U (change A ((x-r) u) - l u) _
    simpa only [add_sub_cancel_right] using (ha u).sub (l u)
  have hg (u : Fin h) : Fixed (b*c) U (adjusted A g r u) :=
    (((s.fixed u).mono hs).multiple (dvd_mul_right _ _)).sub
      (((hf u).src.sub (hf u).dst).multiple (dvd_mul_left _ _))
  have hd (u : Fin h) : Level U d (adjusted A g r u) :=
    ((s.correction u).mono hs).sub ((hl u).src.sub (hl u).dst)
  have hbc := Nat.mul_pos s.den hc
  exact ⟨U,δ',b*c,r,hu,hs,hbc,hl,fun u => (hf u).multiple (dvd_mul_left _ _),
    fun u => (hx u).sub (hl u),hb,
    fun u => stable (hd u) (hg u) (hv u) hbc A.grows hR,hg,hv,ha⟩
end
end Liouville.Coeff
