import Liouville.FreezePieces
namespace Liouville.Interval
open Finset
noncomputable section
variable {d m L : ℕ} {U : Set (BoxTest (d+1))} {δ ε : ℝ}

theorem freeze_uniform (h : UniformGrid U) (hm : 0 < m)
    (hd : 0 < δ) (he : 0 ≤ ε) (ha : ((2:ℝ)^(d+1)+1)*ε ≤ δ) (L : ℕ) :
    ∃ B R : ℕ, ∀ Y N : ℕ, 2 ≤ Y → R*Y^2 ≤ N →
      ∀ F : BoxTest (d+1), (∀ n, |F n| ≤ 1) → Freezes U m L N ε F →
      ∃ bad : Finset ℕ, bad.card ≤ B ∧
      ∀ p : ℕ, p.Prime → p ≤ Y → p ∉ bad → ∀ t : BlockPoint (d+1) p,
        |boxError t (onBox N F)| ≤ 2*(2*δ)*2^(d+1)*(N:ℝ)^(d+1) := by
  classical
  let C := ((2:ℝ)^(d+1)+1)*1
  have hc : 0 ≤ C := by unfold C; positivity
  obtain ⟨K₀,hK₀⟩ := exists_nat_gt (boundaryCost d * C / (2*δ))
  let K := K₀+L+1
  have hk : 0 < K := Nat.succ_pos _
  have hcost : (boundaryCost d:ℝ)*C ≤ (2*δ)*K := by
    rw [mul_comm (2*δ)]
    exact ((div_lt_iff₀ (by positivity : 0 < 2*δ)).mp
      (hK₀.trans_le (Nat.cast_le.mpr (by unfold K; omega : K₀ ≤ K)))).le
  obtain ⟨B,R,hu⟩ := h δ hd
  let J := K*m
  have hj : 0 < J := Nat.mul_pos hk hm
  refine ⟨m+1+K^(d+1)*(m^(d+1)*B),(J+R+1)*J,?_⟩
  intro Y N hy hn F hf hfr
  let H := N/J+1
  have hh : 0 < H := Nat.succ_pos _
  have hy' : 0 < Y := by omega
  have hn' : (J+R+1)*Y^2*J ≤ N := by rw [mul_right_comm]; exact hn
  have hb := (Nat.le_div_iff_mul_le hj).mpr hn'
  have hN : J*J ≤ N :=
    (Nat.mul_le_mul_right _ ((show J ≤ J+R+1 by omega).trans
      (Nat.le_mul_of_pos_right _ (by positivity : 0 < Y^2)))).trans hn'
  have hr : R*Y^2 ≤ H := (Nat.mul_le_mul_right _ (by omega : R ≤ J+R+1)).trans
    (hb.trans (Nat.le_succ _))
  have hyH : Y ≤ H := calc
    Y ≤ Y^2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ hy'
    _ ≤ (J+R+1)*Y^2 := Nat.le_mul_of_pos_left _ (by omega)
    _ ≤ _ := hb.trans (Nat.le_succ _)
  obtain ⟨hlo,hhi,hsize⟩ := block_sizes hj hN
  have hlow : (K-1)*(m*H) ≤ N := by
    rw [← mul_assoc]
    apply le_trans _ hlo
    apply Nat.mul_le_mul_right
    unfold J
    rw [Nat.sub_mul,one_mul]
    omega
  have hl : L*(m*H) ≤ N :=
    (Nat.mul_le_mul_right _ (by unfold K; omega : L ≤ K-1)).trans hlow
  have hpiece (b : BlockPoint (d+1) K) : ∃ bad : Finset ℕ, bad.card ≤ m^(d+1)*B ∧
      ∀ p : ℕ, p.Prime → p ≤ Y → p ∉ bad → Nat.Coprime p m → ∀ t : BlockPoint (d+1) p,
        b ∉ outerBlocks d K →
        |boxError t (patch (H := m*H) N F b)| ≤ 2*δ*((m*H:ℕ):ℝ)^(d+1) := by
    by_cases hbo : b ∈ outerBlocks d K
    · exact ⟨∅,by simp,fun _ _ _ _ _ _ hn => False.elim (hn hbo)⟩
    obtain ⟨bad,hc',ht⟩ := freeze_patch hfr hm hh hlow hl hyH he ha (hu Y H hy hr) b hbo
    exact ⟨bad,hc',fun p hp hyb hbad hcop t _ => ht p hp hyb hbad hcop t⟩
  choose bad hbad ht using hpiece
  refine ⟨range (m+1) ∪ univ.biUnion bad,?_,?_⟩
  · apply (card_union_le _ _).trans
    rw [card_range]
    apply Nat.add_le_add_left
    exact card_biUnion_le.trans ((sum_le_sum (fun b _ => hbad b)).trans_eq (by simp [BlockPoint]))
  intro p hp hpy hnot t
  simp only [mem_union,mem_range,not_or,not_lt] at hnot
  have hcop : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr
    (fun hdvd => by have := Nat.le_of_dvd hm hdvd; omega)
  change N ≤ K*m*H at hhi
  change K*m*H ≤ 2*N at hsize
  rw [mul_assoc] at hhi hsize
  obtain ⟨u,heq⟩ := patch_sum (Nat.mul_pos hm hh) hhi hp.pos t F
  rw [heq]
  have hout := (outer_count d K).trans (Nat.mul_le_mul_right (K^d)
    (show d+1 ≤ boundaryCost d from Nat.le_add_right _ _))
  apply block_budget (by positivity : 0 < 2*δ) hc hcost hsize le_rfl _ hout
  · intro b
    apply box_mass (hpy.trans (hyH.trans (Nat.le_mul_of_pos_left H hm))) (u b) _
      (by norm_num : (0:ℝ) ≤ 1)
    intro n
    unfold patch
    split
    · exact hf _
    norm_num
  exact fun b hb' => ht b p hp hpy (fun h' => hnot.2 (mem_biUnion.mpr ⟨b,mem_univ _,h'⟩)) hcop (u b) hb'

end
end Liouville.Interval
