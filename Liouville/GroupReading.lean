import Liouville.BalanceGroups
namespace Liouville.ArrayModel
open Filter Topology Residues
open scoped RealInnerProductSpace
noncomputable section
variable {H E : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (A : ArrayModel H E)

/-- For each group count, choose one balanced partition and represent its lifts on a common
refinement and supply the two orthogonality properties. -/
def GroupReading (x : H) (s y : E) : Prop :=
  ∃ g : ℕ → ℕ → ℝ, (∀ n t, |g n t| ≤ 1) ∧
    Tendsto (fun n => meanOn (A.X n) (fun t => g n t ^ 2)) atTop (𝓝 (‖x‖^2)) ∧
  ∀ K : ℕ, 0 < K → ∃ c : ∀ n, Band A.a (A.X n) → Fin K,
    (∀ i, Tendsto (fun n => groupMass (bin (c n) i)) atTop (𝓝 (Real.log 2/K))) ∧
    ∃ (φ : ℕ → ℕ) (u v : Fin K → E), Tendsto φ atTop atTop ∧
      s = ∑ i, u i ∧ y = ∑ i, v i ∧
      (∀ i j, ⟪u i - v i,v j⟫ = 0) ∧ (∀ i j, i ≠ j → ⟪u i - v i,u j⟫ = 0) ∧
      ∀ i, Tendsto (fun n => meanOn (A.X (φ n)) (fun t =>
        (groupLift (bin (c (φ n)) i) (g (φ n)) t)^2)) atTop (𝓝 (‖u i‖^2))

theorem group_estimate (hm : MertensInput) {x : H} (_hx : x ∈ A.G) {s y : E}
    (h : A.GroupReading x s y) : PrimeGroups s y (‖x‖^2 / Real.log 2) := by
  refine ⟨1,?_⟩
  intro K hk
  obtain ⟨g,hg,hn,h⟩ := h
  obtain ⟨c,hc,φ,u,v,hφ,hs,hy,hp,ho,ht⟩ := h K hk
  refine ⟨u,v,hs,hy,hp,ho,fun i => ?_⟩
  exact group_limit hm A.pos A.small (A.grows.comp hφ) hk (fun n => bin (c (φ n)) i)
    ((hc i).comp hφ) (g := g ∘ φ) (fun n => hg (φ n))
    (hn.comp hφ) (ht i)

end
end Liouville.ArrayModel
