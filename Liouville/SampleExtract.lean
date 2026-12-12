import Liouville.SampleStats
namespace Liouville.Sample
open Residues Windows Filter Topology
noncomputable section

theorem approx_limit (u : ℕ → ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ v : ℕ → ℝ, (∃ c, Tendsto v atTop (𝓝 c)) ∧
      ∀ᶠ n in atTop, |u n-v n| ≤ ε) : ∃ c, Tendsto u atTop (𝓝 c) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε he
  obtain ⟨v,⟨c,hc⟩,hv⟩ := h (ε/5) (by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hv.and (Metric.tendsto_nhds.mp hc (ε/5) (by positivity)))
  refine ⟨N,fun m hm n hn => ?_⟩
  obtain ⟨h₁,h₂⟩ := hN m hm
  obtain ⟨h₃,h₄⟩ := hN n hn
  rw [Real.dist_eq] at h₂ h₄ ⊢
  apply abs_sub_lt_iff.mpr
  constructor <;> linarith [(abs_le.mp h₁).1,(abs_le.mp h₁).2,(abs_le.mp h₃).1,
    (abs_le.mp h₃).2,(abs_lt.mp h₂).1,(abs_lt.mp h₂).2,(abs_lt.mp h₄).1,(abs_lt.mp h₄).2]

structure Family (V : Type) [AddCommGroup V] [Module ℝ V] where
  X : ℕ → ℕ
  grows : Tendsto X atTop atTop
  a : ℝ
  pos : 0 < a
  small : 8*a < 1
  B : Set V
  scale : ∀ x : V, ∃ r : ℝ, ∃ y ∈ B, x = r • y
  seed : V
  member : seed ∈ B
  v : V →ₗ[ℝ] Rows
  bounded : ∀ x ∈ B, ∀ n t, |v x n t| ≤ 1
  short : ∀ x ∈ B, ShortBlocks a X (v x)
  stride : ∀ x ∈ B, StrideBlocks a X (v x)
  seq : ℕ → V
  inside : ∀ i, seq i ∈ B
  approx : ∀ x ∈ B, ∀ δ : ℝ, 0 < δ → ∃ i, ∀ᶠ n in atTop,
    ∀ t, |v x n t - v (seq i) n t| ≤ δ

namespace Family
variable {V : Type} [AddCommGroup V] [Module ℝ V] (F : Family V)

structure Limits where
  φ : ℕ → ℕ
  mono : StrictMono φ
  large : ∀ n, 2 ≤ F.X (φ n)
  limit : ∀ x ∈ F.B, ∀ y ∈ F.B, ∀ k : Kind, ∃ c, Tendsto (fun n =>
    stat F.a (F.X (φ n)) (F.v x (φ n)) (F.v y (φ n)) k) atTop (𝓝 c)

theorem extract : Nonempty F.Limits := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (F.grows.eventually (eventually_ge_atTop 2))
  let G (n : ℕ) (i : ℕ × ℕ × Kind) := stat F.a (F.X (n+N)) (F.v (F.seq i.1) (n+N))
    (F.v (F.seq i.2.1) (n+N)) i.2.2
  have hb (n : ℕ) : G n ∈ Set.Icc (fun _ => (-1:ℝ)) (fun _ => 1) := by
    have h (i : ℕ × ℕ × Kind) : -1 ≤ G n i ∧ G n i ≤ 1 :=
      abs_le.mp (stat_bound (hN _ (by omega)) (F.bounded _ (F.inside i.1) _)
        (F.bounded _ (F.inside i.2.1) _) _)
    exact ⟨fun i => (h i).1,fun i => (h i).2⟩
  obtain ⟨p,_,ψ,hψ,ht⟩ := isCompact_Icc.tendsto_subseq hb
  let φ := fun n => ψ n+N
  have hm : StrictMono φ := fun _ _ h => Nat.add_lt_add_right (hψ h) _
  have hl (n : ℕ) : 2 ≤ F.X (φ n) := hN _ (by unfold φ; omega)
  refine ⟨φ,hm,hl,?_⟩
  intro x hx y hy k
  apply approx_limit
  intro ε he
  obtain ⟨i,hi⟩ := F.approx x hx (ε/2) (by positivity)
  obtain ⟨j,hj⟩ := F.approx y hy (ε/2) (by positivity)
  refine ⟨fun n => G (ψ n) (i,j,k),⟨p (i,j,k),tendsto_pi_nhds.mp ht (i,j,k)⟩,?_⟩
  filter_upwards [hm.tendsto_atTop.eventually hi,hm.tendsto_atTop.eventually hj] with n hn hn'
  exact (stat_diff (a := F.a) (hl n) (by positivity : 0 ≤ ε/2)
    (F.bounded _ hx _) (F.bounded _ hy _) (F.bounded _ (F.inside i) _) hn hn' k).trans
    (by linarith)

end Family
end
end Liouville.Sample
