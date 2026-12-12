import Liouville.AssignmentEstimate
namespace Liouville.Interval
open Filter Topology Residues
noncomputable section

def AssignmentLaw (D : Catalog) (d : ℕ) (a b : ℝ) :=
  ∀ i c e : ℕ, ∀ z : ℚ, ∀ η : ℝ, 0 < η →
    ∃ B n : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ x : ℕ in atTop, ∀ g w, (D.O c).onTiles (width a b i x) g →
        (D.O e).onTiles (width a b (i+1) x) w →
        ∀ u v : Finset (Band a x), Disjoint u v →
          Parts u v g w z d (width a b (i+1) x) B n η C

theorem AssignmentLaw.comparison {D : Catalog} {d : ℕ} {a b : ℝ}
    (h : AssignmentLaw D d a b) (hm : MertensInput) (ha : 0 < a) :
    PrimeComparison D d a b := by
  intro i c e z τ ht _
  let m := 2^d
  let K := ((m:ℝ)+(1+Real.log 2))^m
  have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hk : 0 < K := by unfold K; positivity
  let η := τ^m/2/K
  have he : 0 < η := by unfold η; positivity
  obtain ⟨B,n,C,hc,hh⟩ := h i c e z η he
  let F := logFamily hm ha (show Tendsto (fun n : ℕ => n) atTop atTop from tendsto_id)
  let P := fun x => (bandMass a x)⁻¹ * F.δ x
  have hp : Tendsto P atTop (𝓝 0) := by
    simpa only [mul_zero] using ((bandMass_limit hm ha).inv₀ hl.ne').mul F.vanishes
  have hK : Tendsto (fun x => ((m:ℝ) + (1+bandMass a x))^m) atTop (𝓝 K) :=
    (((bandMass_limit hm ha).const_add 1).const_add (m:ℝ)).pow m
  have hlim := hK.mul (((hp.const_mul (Subgrid.cap B n:ℝ)).const_mul C).const_add η)
  simp only [mul_zero,add_zero] at hlim
  have hs : K*η < τ^m := by
    unfold η
    rw [mul_div_cancel₀ _ hk.ne']
    exact half_lt_self (by positivity)
  filter_upwards [hh,hlim.eventually (gt_mem_nhds hs),
    (bandMass_limit hm ha).eventually (lt_mem_nhds hl)] with x hx hbudget hz
  intro g w hg hw u v huv
  have hpx : 0 ≤ P x := by
    change 0 ≤ (bandMass a x)⁻¹ * (1/(radius a x^4+1)*2)
    positivity
  apply assemble (hx _ _ hg hw u v huv) hz he.le hc hpx
    (fun t => mul_le_mul_of_nonneg_left (F.small x t.val) (by positivity))
  exact (mul_le_mul_of_nonneg_right (assignment_total u m) (by positivity :
    0 ≤ η + C * (Subgrid.cap B n * P x))).trans hbudget.le

end
end Liouville.Interval
