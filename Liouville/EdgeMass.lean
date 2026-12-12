import Liouville.TileGap
namespace Liouville.Interval
open Fit Finset Residues
noncomputable section
variable {x T : ℕ}

theorem missing (hx : 2 ≤ x) (ht : 0 < T) :
    (Ico x (x^2) \ (layout hx T).sites).card ≤ 2*T := by
  have hs : Ico x (x^2) \ (layout hx T).sites ⊆ Ico x (x+T) ∪ Ico (x^2-T) (x^2) := by
    intro i hi
    obtain ⟨hi,ho⟩ := mem_sdiff.mp hi
    rw [mem_Ico] at hi
    rw [mem_union,mem_Ico,mem_Ico]
    by_contra h
    have hl := Nat.div_mul_le_self (i+1) T
    have hu := Nat.lt_mul_div_succ (i+1) ht
    rw [Nat.mul_succ,Nat.mul_comm T] at hu
    have hf : Full x T ((i+1)/T) := by
      unfold Full
      have := Nat.div_le_self (i+1) T
      omega
    apply ho
    letI := (layout hx T).fj
    exact mem_biUnion.mpr ⟨(⟨_,hf⟩ : Index x T),mem_univ _,(tile_iff _ _).mpr ⟨hl,hu⟩⟩
  apply (card_le_card hs).trans
  apply (card_union_le _ _).trans
  rw [Nat.card_Ico,Nat.card_Ico]
  omega

theorem edge_cost (hx : 2 ≤ x) (ht : 0 < T) {e : ℝ}
    (hw : (T:ℝ) ≤ ((x:ℝ)+1)*e) :
    ∑ i ∈ Ico x (x^2) \ (layout hx T).sites, 1/((i:ℝ)+1) ≤ 2*e := by
  let s := Ico x (x^2) \ (layout hx T).sites
  apply le_trans (b := ∑ _ ∈ s, 1/((x:ℝ)+1))
  · apply sum_le_sum
    intro i hi
    apply one_div_le_one_div_of_le (by positivity)
    have h : x ≤ i := (mem_Ico.mp (mem_sdiff.mp hi).1).1
    gcongr
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
  have hh : (s.card:ℝ) ≤ 2*T := by exact_mod_cast missing hx ht
  linarith

theorem gap_one (hx : 2 ≤ x) (ht : 0 < T) {e : ℝ} (he : 0 ≤ e)
    (hw : (T:ℝ) ≤ ((x:ℝ)+1)*e) :
    (layout hx T).gap (fun _ => 1) ≤ 5*e := by
  let L := layout hx T
  letI := L.fj
  let w (i : ℕ) := 1/((i:ℝ)+1)
  have hs : (∑ i ∈ L.sites, w i) ≤
      (∑ j, ∑ i ∈ L.block j, L.weight j*1) + (∑ i ∈ L.sites, w i)*e := by
    rw [Layout.sites,sum_biUnion L.disjoint,sum_mul,← sum_add_distrib]
    apply sum_le_sum
    intro j _
    rw [sum_mul,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    have h := L.site_cost (R := 1) zero_le_one he (by simpa [L,layout] using hw)
      (z := -1) (by norm_num) j i hi
    unfold w
    linarith
  have hb : (∑ i ∈ L.sites, w i) ≤ mass x (x^2) :=
    sum_le_sum_of_subset_of_nonneg L.subset fun _ _ _ => by positivity
  have hu : mass x (x^2) ≤ 2*e + ∑ i ∈ L.sites, w i := by
    exact (sum_sdiff L.subset (f := w)).symm.le.trans (add_le_add (edge_cost hx ht hw) le_rfl)
  change L.gap (fun _ => 1) ≤ _
  rw [Layout.gap,mean_const L.positive,Layout.integral]
  simp_rw [L.weighted]
  rw [← sum_div,sub_le_comm,le_div_iff₀ L.positive]
  nlinarith [harm_lower hx]

end
end Liouville.Interval
