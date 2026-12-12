import Liouville.CoeffMixer
import Liouville.CoeffSmall
import Liouville.CoeffCosts
import Liouville.CoeffParameters
namespace Liouville.Coeff
open Finset Tower Filter Topology Residues.Cyclic
noncomputable section
open scoped Classical
variable {I G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
  {M : Model P Γ} {A : M.Sequence I} {E U : ℕ → Finset I} {R : ℕ → ℕ}
  {b B j : ℕ} {δ : ℝ}

variable {a : ℕ → ℝ → ℝ}

theorem uniform (pnt : PrimeAsymptotics) (hp : LinearInput)
    (hE : Many A E δ) (hR : Huge A.Y R) (hb : 0 < b) (hj : 0 < j)
    (h : Relation A E R b B j a) :
    ∃ d B' : ℕ, 0 < d ∧ ∀ᶠ i in atTop, ∃ U ⊆ E i,
      δ/2*A.Y i*((A.Q i).card:ℝ)^2 ≤ U.card ∧
      Pinned (A.D i) U d ((A.Y i:ℝ)^B'/(R i:ℝ)^j) (a i) := by
  obtain ⟨hd,hE⟩ := hE
  obtain ⟨n,C,N,hn,hs,hm⟩ := hp.cutoff A pnt hj hd
  obtain ⟨B',he⟩ := tiny A.grows hR b B hj
  refine ⟨b*N.factorial,B',Nat.mul_pos hb (Nat.factorial_pos _),?_⟩
  filter_upwards [A.size,A.grows.eventually (eventually_ge_atTop 3),hE,h,he,hm,
    costs A pnt j hd] with i hv hy hE ha he hm ht
  obtain ⟨K,ε,hK,hε,hm,hδ⟩ := hm
  obtain ⟨P₀,t,hP,hpy,hq,ht,hl⟩ := ht
  have hy' : 3 ≤ A.Y i := by exact_mod_cast hy
  obtain ⟨k,h₁,h₂,h₃,hZ,h₄,h₅,h₆⟩ := params hP hpy hy' j
  obtain ⟨htiny,hF⟩ := he P₀ k hpy h₂ h₃
  let T : Part (A.D i) := ⟨(A.D i).vertices,E i,Subset.rfl,hE.1,
    fun l hh => (A.D i).inside _ (hE.1 hh)⟩
  have hcount := count hy' h₁ (show T.verts.card ≤ 2*A.Y i by
    change (A.D i).vertices.card ≤ _
    exact_mod_cast hv) ((Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h₆ 2)).trans ht)
  have hc := h₄.trans (le_refl _)
  have h₇ := Nat.add_le_add hc h₅
  rw [← Nat.add_mul,show 6+(6*j+1) = 6*j+7 by omega] at h₇
  have hc' := (Nat.cast_le.mpr (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 h₇)) t)).trans hl
  obtain ⟨U,hu,hd',hu'⟩ := hm.finite (A:=T) (a:=a i) (A.sites i) (by omega) hv hK hε hs
    hb hj hn (by positivity) hd ha hq hcount (by omega) hZ le_rfl htiny hc' hδ hE.2
  exact ⟨U,hu,hd',fun e he => ⟨(hu' e he).1.mono hF,(hu' e he).2.mono hF⟩⟩
end
end Liouville.Coeff
