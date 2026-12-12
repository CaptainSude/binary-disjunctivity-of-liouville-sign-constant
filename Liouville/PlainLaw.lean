import Liouville.BlockBudget
namespace Liouville.Interval
open Fit Finset
noncomputable section

def PlainLaw (D : Catalog) (d : ℕ) :=
  ∀ c e : ℕ, ∀ C δ : ℝ, 0 < C → 0 < δ →
    ∃ B R : ℕ, ∀ Y H : ℕ, 0 < Y → R*Y^2 ≤ H →
      ∀ V : Vertex d → Row, (∀ A, plain (D.O c) C (V A) ∨ plain (D.O e) C (V A)) →
      ∃ bad : Finset ℕ, bad.card ≤ B ∧
      ∀ p : ℕ, p.Prime → p ≤ Y → p ∉ bad → ∀ t : BlockPoint (d+1) p,
        |boxError t (segmentProduct (N := H) V)| ≤ δ*(H:ℝ)^(d+1)

theorem PlainLaw.segments {D : Catalog} {d : ℕ} (h : PlainLaw D d) : SegmentLaw D d := by
  classical
  intro c e C ε hc he
  let δ := ε/(2*2^(d+1))
  have hd : 0 < δ := by unfold δ; positivity
  have hs : 2*δ*2^(d+1) ≤ ε := by unfold δ; apply le_of_eq; field_simp
  let A := massCost d C
  have ha : 0 ≤ A := by unfold A massCost; positivity
  obtain ⟨K,hK⟩ := exists_nat_gt (boundaryCost d * A / δ)
  have hk : 0 < K := by exact_mod_cast (lt_of_le_of_lt (by positivity) hK : (0:ℝ) < K)
  have hcost : (boundaryCost d:ℝ)*A ≤ δ*K := by rw [mul_comm δ]; exact ((div_lt_iff₀ hd).mp hK).le
  obtain ⟨B,R,hu⟩ := h c e C δ hc hd
  refine ⟨K^(d+1)*B,(K+R+1)*K,?_⟩
  intro Y N hy hn V hv
  let H := N/K+1
  have hn' : (K+R+1)*Y^2*K ≤ N := by rw [mul_right_comm]; exact hn
  have hb := (Nat.le_div_iff_mul_le hk).mpr hn'
  have hN : K*K ≤ N :=
    (Nat.mul_le_mul_right _ ((show K ≤ K+R+1 by omega).trans
      (Nat.le_mul_of_pos_right _ (by positivity : 0 < Y^2)))).trans hn'
  have hr : R*Y^2 ≤ H := (Nat.mul_le_mul_right _ (by omega : R ≤ K+R+1)).trans
    (hb.trans (Nat.le_succ _))
  have hy' : Y ≤ H := calc
    Y ≤ Y^2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ hy
    _ ≤ (K+R+1)*Y^2 := Nat.le_mul_of_pos_left _ (by omega)
    _ ≤ _ := hb.trans (Nat.le_succ _)
  have hh : 0 < H := Nat.succ_pos _
  obtain ⟨hlo,hhi,hsize⟩ := block_sizes hk hN
  obtain ⟨S,hS,hW⟩ := plain_blocks hv hh hlo
  have hpiece (b : BlockPoint (d+1) K) : ∃ bad : Finset ℕ, bad.card ≤ B ∧
      ∀ p : ℕ, p.Prime → p ≤ Y → p ∉ bad → ∀ t : BlockPoint (d+1) p, b ∉ S →
        |boxError t (localProduct (H := H) N V b)| ≤ δ*(H:ℝ)^(d+1) := by
    by_cases hbb : b ∈ S
    · exact ⟨∅,by simp,fun _ _ _ _ _ h' => False.elim (h' hbb)⟩
    obtain ⟨W,hw,heq⟩ := hW b hbb
    obtain ⟨bad,hbad,ht⟩ := hu Y H hy hr W hw
    exact ⟨bad,hbad,fun p hp hl hm t _ => by rw [heq]; exact ht p hp hl hm t⟩
  choose bad hbad ht using hpiece
  refine ⟨univ.biUnion bad,?_,?_⟩
  · apply card_biUnion_le.trans
    apply (sum_le_sum (fun b _ => hbad b)).trans_eq
    simp [BlockPoint]
  intro p hp hl hm t
  obtain ⟨u,heq⟩ := block_sum hh hhi hp.pos t V
  rw [heq]
  apply block_budget hd ha hcost hsize hs S hS
  · intro b
    exact box_mass (hl.trans hy') (u b) _ (pow_nonneg hc.le _) (local_bound hv hc.le b)
  intro b hb'
  exact ht b p hp hl (fun h' => hm (mem_biUnion.mpr ⟨b,mem_univ _,h'⟩)) (u b) hb'

end
end Liouville.Interval
