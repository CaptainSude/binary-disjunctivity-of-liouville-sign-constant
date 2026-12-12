import Liouville.BalanceGroups
namespace Liouville.Residues
open Filter Topology Finset
noncomputable section
variable {K : ℕ}

theorem point_balance (a : ℝ) (x : ℕ) (hk : 0 < K) :
    ∃ c : Band a x → Fin K, ∀ i,
      |groupMass (bin c i) - bandMass a x/K| ≤ 1/(radius a x^4+1)*2 := by
  let w (t : Band a x) := 1/(t.val:ℝ)
  have hw (t : Band a x) : 0 ≤ w t ∧ w t ≤ 1/(radius a x^4+1)*2 := by
    have ht := (logBand_mem.mp t.property).2.1
    have hp : (1:ℝ) ≤ t.val := by exact_mod_cast (logBand_mem.mp t.property).1.pos
    unfold w
    refine ⟨by positivity,?_⟩
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by linarith) (by positivity)]
    linarith
  obtain ⟨c,hc⟩ := balance_groups hk univ w (by positivity : 0 ≤ 1/(radius a x^4+1)*2) hw
  refine ⟨c,fun i => ?_⟩
  unfold groupMass bin
  rw [sum_filter]
  exact load_error hk univ w c hc i

/-- Chosen before any extraction of arrays or subsequences. -/
def colours (a : ℝ) (hk : 0 < K) (x : ℕ) := (point_balance a x hk).choose

theorem colours_limit (hm : MertensInput) {a : ℝ} (ha : 0 < a)
    {X : ℕ → ℕ} (hx : Tendsto X atTop atTop) (hk : 0 < K) (i : Fin K) :
    Tendsto (fun n => groupMass (bin (colours a hk (X n)) i)) atTop (𝓝 (Real.log 2/K)) := by
  let F := logFamily hm ha hx
  have he (n : ℕ) : |groupMass (bin (colours a hk (X n)) i) - bandMass a (X n)/K| ≤ F.δ n :=
    (point_balance a (X n) hk).choose_spec i
  have ht := ((bandMass_limit hm ha).comp hx).div_const (K:ℝ)
  have hl := ht.sub F.vanishes
  have hu := ht.add F.vanishes
  rw [sub_zero] at hl
  rw [add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · exact Eventually.of_forall fun n => by
      simp only [Function.comp_apply]; linarith [(abs_le.mp (he n)).1]
  · exact Eventually.of_forall fun n => by
      simp only [Function.comp_apply]; linarith [(abs_le.mp (he n)).2]

end
end Liouville.Residues
