import Liouville.ReturnPair
namespace Liouville
open Filter Topology Residues Fit OrbitPredictor
noncomputable section
variable {H E : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {C : CountModel H E} {D : Set H} {G : Generators C D} {v : H} {c : ℕ → H}

theorem probe_start (a : ℕ) (R : G.Comparisons v c) (hy : ∀ n, G.Y n = G.X n ^ 2)
    (near : ∀ j, ‖v-c j‖ < tolerance j) (w : ℕ → ℕ → Row)
    (close : ∀ j, Tendsto (fun n => meanOn (G.X n)
      (fun t => (G.v (c j) n t - w j n t)^2)) atTop (𝓝 0))
    {δ : ℝ} (hd : 0 < δ) :
    ∃ j ≥ a, ∀ᶠ n in atTop, ∀ f : Row, (∀ t, |f t| ≤ 1) →
      score (G.X n) (sign-f) (w j n) < δ/8 →
      G.corr v ≤ |pair (G.X n) (G.Y n) (G.v (R.seq n) n) (dilate 1 f)| + δ := by
  obtain ⟨j,hja,hj⟩ := return_start a R hy near hd
  refine ⟨j,hja,?_⟩
  filter_upwards [hj,(close j).eventually (gt_mem_nhds (by positivity : 0 < (δ/16)^2))]
    with n hn h
  intro f hf hs
  apply hn f hf
  have hp := G.positive n
  rw [hy] at hp
  have h₁ := pair_near hp (by positivity : 0 < δ/16) h (fun i => (sign_abs i).le)
  have h₂ := pair_near hp (by positivity : 0 < δ/16) h hf
  change |pair (G.X n) (G.X n ^ 2) (sign-f) (w j n)| < δ/8 at hs
  change |pair (G.X n) (G.X n ^ 2) (sign-f) (G.v (c j) n)| < δ/4
  rw [pair_sub,pair_comm _ _ sign,pair_comm _ _ f] at hs ⊢
  rw [abs_lt] at hs ⊢
  constructor <;> linarith [(abs_le.mp h₁).1,(abs_le.mp h₁).2,(abs_le.mp h₂).1,(abs_le.mp h₂).2]

namespace Generated.Basis
variable (P : Basis) (hm : MertensInput) (depth : ℕ → ℕ)

theorem probe_close (i m : ℕ) :
    Tendsto (fun n => meanOn (P.data.W.X n)
      (fun t => ((P.data.A hm).v (P.inc hm (P.generator depth i m)) n t -
        P.data.v (P.generator depth i m) n t)^2)) atTop (𝓝 0) := by
  let D := P.data.slices hm
  let x := P.generator depth i m
  have he : D.S.inc (D.reps.pick (D.S.inc x)) = D.S.inc x :=
    D.reps.right _ ⟨x,P.generator_mem depth i m,rfl⟩
  have h := D.S.distance D.gram_limit (D.reps.pick (D.S.inc x)) x
  rw [he,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0)] at h
  exact h

end Generated.Basis
end
end Liouville
