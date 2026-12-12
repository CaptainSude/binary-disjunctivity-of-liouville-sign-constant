import Liouville.WaveFrame
namespace Liouville.Abelian
open Finset Sliding Fit Collision Filter
noncomputable section

variable {b n : ℕ} {K : ℝ} {G : ℕ → Mesh} {D : FlatFields G b n K}
  {A : Scales} {φ : ℕ → ℕ}

/-- Fixed observable, uniformly bounded scales, and the link from the
original correlations to sampled lifted paths on each residue class. -/
def Presentation (D : FlatFields G b n K) (A : Scales) (φ : ℕ → ℕ) :=
  ∃ (ψ : ℕ → ℕ) (F : C(Point b, ℝ)) (q d : ℕ) (hq : 0 < q) (E η : ℝ),
    Tendsto ψ atTop atTop ∧ 0 ≤ E ∧ 0 < η ∧
    ∀ᶠ i in atTop, Frame D i (A.X (φ (ψ i))) (A.H (φ (ψ i))) d F hq E η

theorem Presentation.extract (h : Presentation D A φ) (hφ : Tendsto φ atTop atTop)
    (hd : D.Tracks) :
    ∃ B : Sliding.Parameters, ∃ᶠ n in atTop, Cluster B (A.X (φ n)) (A.H (φ n)) := by
  obtain ⟨ψ,F,q,d,hq,E,η,hψ,hE,he,hf⟩ := h
  obtain ⟨τ,N,s,ht,hs,ha⟩ := hd
  obtain ⟨L,hl,hb⟩ := ha 2 (by norm_num)
  obtain ⟨m,hm,P,hF⟩ := approximate F (half_pos he)
  obtain ⟨U,hu,hp⟩ := wave_budget P
  let B := settings b m d hq hm hu (add_nonneg hl hE) he ht
  have hn := tendsto_add_atTop_nat N
  have hl' := hφ.comp (hψ.comp hn)
  have hx := (tendsto_natCast_atTop_atTop (R := ℝ)).comp (A.large.comp hl')
  refine ⟨B,(hψ.comp hn).frequently (Eventually.frequently ?_)⟩
  filter_upwards [hn.eventually hf,hb,hx.eventually (eventually_ge_atTop (b*U)),
    (A.long.comp hl').eventually (eventually_gt_atTop 0)] with i hi h₁ h₂ h₃
  exact hi.cluster h₃ hm hu (add_nonneg hl hE) he ht hp h₂ hF (s i) (hs i) h₁

end
end Liouville.Abelian
