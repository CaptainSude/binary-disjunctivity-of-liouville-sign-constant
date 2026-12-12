import Liouville.GroupLimit
namespace Liouville.Residues
open Finset Filter Topology
noncomputable section
variable {I : Type} {K : ℕ}

def load (s : Finset I) (w : I → ℝ) (c : I → Fin K) (i : Fin K) :=
  ∑ t ∈ s, if c t = i then w t else 0

theorem balance_groups (hk : 0 < K) (s : Finset I) (w : I → ℝ)
    {δ : ℝ} (hd : 0 ≤ δ) (hw : ∀ t, 0 ≤ w t ∧ w t ≤ δ) :
    ∃ c : I → Fin K, ∀ i j, load s w c i ≤ load s w c j + δ := by
  classical
  letI : Nonempty (Fin K) := ⟨⟨0,hk⟩⟩
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => ⟨0,hk⟩,fun i j => by simpa [load] using hd⟩
  | @insert t s ht ih =>
    obtain ⟨c,hc⟩ := ih
    obtain ⟨k,_,hmin⟩ := exists_min_image univ (load s w c) univ_nonempty
    let d := Function.update c t k
    have he (i : Fin K) : load (insert t s) w d i =
        (if k = i then w t else 0) + load s w c i := by
      unfold load
      rw [sum_insert ht]
      have hdt : d t = k := Function.update_self _ _ _
      rw [hdt]
      congr 1
      apply sum_congr rfl
      intro u hu
      rw [show d u = c u from Function.update_of_ne (by rintro rfl; contradiction) _ _]
    refine ⟨d,?_⟩
    intro i j
    rw [he,he]
    by_cases hki : k = i
    · subst i
      split_ifs <;> linarith [hmin j (mem_univ j),(hw t).1,(hw t).2]
    · rw [if_neg hki]
      split <;> linarith [hc i j,(hw t).1]

theorem load_error (hk : 0 < K) (s : Finset I) (w : I → ℝ) {δ : ℝ}
    (c : I → Fin K) (hc : ∀ i j, load s w c i ≤ load s w c j + δ) (i : Fin K) :
    |load s w c i - (∑ t ∈ s, w t)/K| ≤ δ := by
  have he : ∑ j, load s w c j = ∑ t ∈ s, w t := by
    unfold load
    rw [sum_comm]
    simp
  have h₁ := sum_le_sum (s := univ) (fun j _ => hc i j)
  have h₂ := sum_le_sum (s := univ) (fun j _ => hc j i)
  simp only [sum_add_distrib,he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h₁ h₂
  have hp : 0 < (K:ℝ) := by exact_mod_cast hk
  rw [sub_div' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact abs_le.mpr (by constructor <;> linarith)

def bin {a : ℝ} {x : ℕ} (c : Band a x → Fin K) (i : Fin K) := univ.filter (fun u => c u = i)

theorem partition_band (hm : MertensInput) {a : ℝ} (ha : 0 < a)
    {X : ℕ → ℕ} (hx : Tendsto X atTop atTop) (hk : 0 < K) :
    ∃ c : ∀ n, Band a (X n) → Fin K, ∀ i, Tendsto (fun n => groupMass (bin (c n) i))
      atTop (𝓝 (Real.log 2/K)) := by
  let F := logFamily hm ha hx
  let w (n : ℕ) (t : Band a (X n)) := 1/(t.val:ℝ)
  have hb (n : ℕ) : ∃ c : Band a (X n) → Fin K, ∀ i j,
      load univ (w n) c i ≤ load univ (w n) c j + F.δ n :=
    balance_groups hk univ (w n) (by unfold F logFamily; dsimp; positivity)
      (fun t => ⟨by unfold w; positivity,F.small n t⟩)
  choose c hc using hb
  refine ⟨c,fun i => ?_⟩
  have he (n : ℕ) : |groupMass (bin (c n) i) - bandMass a (X n)/K| ≤ F.δ n := by
    unfold groupMass bin
    rw [sum_filter]
    exact load_error hk univ (w n) (c n) (hc n) i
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
