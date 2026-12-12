import Liouville.CharacterStep
namespace Liouville.Interval
open Subgrid Finset
noncomputable section
variable {d : ℕ}

def Stage (k : ℕ) : ℕ → Set (BoxTest k) → Prop
  | 0, U => ∀ F ∈ U, ∃ c : ℝ, |c| ≤ 1 ∧ ∀ x, F x = c
  | n+1, U => (∀ F ∈ U, ∀ x, |F x| ≤ 1) ∧
      ∀ η ε : ℝ, 0 < η → 0 < ε →
        ∃ (B D m J : ℕ) (L : ℝ) (V : Set (BoxTest k)), 0 < m ∧ 1 ≤ L ∧ Stage k n V ∧
        ∀ N : ℕ, 0 < N → ∀ F ∈ U,
        ∃ (haar : ℝ) (coeff : Fin B → Subgrid.Index k D → ℝ),
          CharacterInput N F η L haar coeff ∧
          ∀ i, SplitAt N L (coeff i) → Freezes V m J N ε F

theorem constant_grid {k p N : ℕ} (t : BlockPoint k p) (hp : 0 < p) (hn : p ≤ N)
    {F : BoxTest k} {c : ℝ} (hc : ∀ x, F x = c) :
    gridMean N p (digitRow t) F = boxMean N F := by
  have hh : 0 < N/p := (Nat.le_div_iff_mul_le hp).mpr (by simpa using hn)
  have hs : 0 < ((gridSet N p (digitRow t)).card:ℝ) := by
    exact_mod_cast (pow_pos hh k).trans_le (grid_count t N).1
  have ht : 0 < (N:ℝ) := by exact_mod_cast hp.trans_le hn
  unfold gridMean boxMean mean sample
  simp only [hc,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  rw [mul_comm _ c,mul_div_cancel_right₀ _ hs.ne',mul_comm _ c,mul_div_cancel_right₀ _ (by positivity)]

theorem Stage.uniform {n : ℕ} {U : Set (BoxTest (d+1))} (h : Stage (d+1) n U) :
    UniformGrid U := by
  induction n generalizing U with
  | zero =>
    rw [Stage] at h
    intro δ hd
    obtain ⟨R,hr⟩ := threshold (d+1) 0 1 (half_pos hd)
    refine ⟨0,R,fun Y N hy hn F hf => ?_⟩
    obtain ⟨c,hc,he⟩ := h F hf
    refine ⟨∅,by simp,fun p hp hpy _ t => ?_⟩
    have he' := hr Y N hy hn
    have hg := constant_grid t hp.pos (hpy.trans he'.1) he
    have hh := he'.raw (half_pos hd) (F := F) (fun x => by rw [he]; exact hc) hp hpy t
      (by rw [hg,sub_self,abs_zero]; exact (half_pos hd).le)
    rwa [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hh
  | succ n ih =>
    rw [Stage] at h
    intro δ hd
    let η := δ/2
    let τ := δ/(4*2^(d+1))
    let ε := τ/(2^(d+1)+1)
    have hη : 0 < η := half_pos hd
    have ht : 0 < τ := by unfold τ; positivity
    have he : 0 < ε := by unfold ε; positivity
    have hcost : ((2:ℝ)^(d+1)+1)*ε ≤ τ := by
      unfold ε
      rw [mul_div_cancel₀ _ (by positivity)]
    obtain ⟨B,D,m,J,L,V,hm,hl,hv,hF⟩ := h.2 η ε hη he
    obtain ⟨R,hr⟩ := threshold (d+1) D L hη
    obtain ⟨B',R',hh⟩ := freeze_uniform (ih hv) hm ht he.le hcost J
    refine ⟨max B B',max R R',fun Y N hy hn F hf => ?_⟩
    have ha := hr Y N hy ((Nat.mul_le_mul_right _ (le_max_left R R')).trans hn)
    obtain ⟨haar,coeff,hχ,hfr⟩ := hF N (lt_of_lt_of_le (by omega) ha.1) F hf
    rcases alternatives ha hy hη hl (h.1 F hf) hχ with ⟨i,hi⟩|⟨bad,hb,hg⟩
    · obtain ⟨bad,hb,hg⟩ := hh Y N hy ((Nat.mul_le_mul_right _ (le_max_right R R')).trans hn)
        F (h.1 F hf) (hfr i hi)
      have hδ : 2*(2*τ)*2^(d+1) = δ := by unfold τ; field_simp; ring
      rw [hδ] at hg
      exact ⟨bad,hb.trans (le_max_right _ _),hg⟩
    have hδ : 2*η = δ := by unfold η; ring
    rw [hδ] at hg
    exact ⟨bad,hb.trans (le_max_left _ _),hg⟩

end
end Liouville.Interval
