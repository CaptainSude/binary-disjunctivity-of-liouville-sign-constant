import Liouville.AssignmentBridge

namespace Liouville.Interval
open Finset
noncomputable section
variable {d L M : ℕ}

theorem spacing_count (S : Finset (Box d L))
    (h : ∀ b ∈ S, ∀ c ∈ S, b.val.2 = c.val.2 →
      b.val.1.val ≡ c.val.1.val [MOD M]) :
    S.card ≤ Fintype.card (Dir d L) * (L/M+1) := by
  let e : S → Dir d L × Fin (L/M+1) := fun b =>
    (b.val.val.2,⟨b.val.val.1.val/M,Nat.lt_succ_of_le (Nat.div_le_div_right b.val.val.1.isLt.le)⟩)
  have he : Function.Injective e := by
    intro b c heq
    obtain ⟨hd,hq⟩ := Prod.mk.inj heq
    have hr := h b b.property c c.property hd
    unfold Nat.ModEq at hr
    have hq' : b.val.val.1.val/M = c.val.val.1.val/M := congrArg Fin.val hq
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext _ hd
    apply Fin.ext
    exact (Nat.div_add_mod b.val.val.1.val M).symm.trans
      (by rw [hr,hq',Nat.div_add_mod])
  simpa using Fintype.card_le_of_injective e he

theorem spacing_density (S : Finset (Box d L)) (hm : M ≤ L) (hl : 0 < L)
    (h : ∀ b ∈ S, ∀ c ∈ S, b.val.2 = c.val.2 →
      b.val.1.val ≡ c.val.1.val [MOD M]) :
    S.card * M ≤ 2 * cost d * Fintype.card (Box d L) := by
  have hh : (L/M+1)*M ≤ 2*L := by
    rw [Nat.add_mul,one_mul]
    have := Nat.div_mul_le_self L M
    omega
  calc
    _ ≤ Fintype.card (Dir d L) * (L/M+1) * M :=
      Nat.mul_le_mul_right _ (spacing_count S h)
    _ ≤ Fintype.card (Dir d L) * (2*L) := by rw [mul_assoc]; gcongr
    _ = 2 * (Fintype.card (Dir d L) * L) := by ring
    _ ≤ _ := by rw [mul_assoc 2 (cost d)]; exact Nat.mul_le_mul_left _ (count_ratio d hl)

theorem vertex_density (S : Finset (Box d L)) (Q : Finset ℕ) (r start : ℕ)
    (hp : ∀ q ∈ Q, Nat.Prime q) (hc : ∀ q ∈ Q, Nat.Coprime q r)
    (hm : (∏ q ∈ Q, q) ≤ L) (hl : 0 < L)
    (hv : ∀ q ∈ Q, ∃ A, ∀ b ∈ S, q ∣ r*(start+(atV b A).val+1)) :
    S.card * (∏ q ∈ Q, q) ≤ 2 * cost d * Fintype.card (Box d L) := by
  apply spacing_density S hm hl
  intro b hb c hc' hd
  rw [Nat.modEq_iff_dvd,Nat.cast_prod]
  apply Finset.prod_dvd_of_coprime
  · intro i hi j hj hij
    exact ((Nat.coprime_primes (hp i hi) (hp j hj)).mpr hij).isCoprime
  intro q hq
  obtain ⟨A,hA⟩ := hv q hq
  have h := Nat.ModEq.cancel_left_of_coprime (hc q hq)
    ((Nat.modEq_zero_iff_dvd.mpr (hA b hb)).trans (Nat.modEq_zero_iff_dvd.mpr (hA c hc')).symm)
  have hv' := Nat.ModEq.add_left_cancel (Nat.ModEq.refl start)
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) h)
  rw [Nat.modEq_iff_dvd,atV_cast,atV_cast,point,point,hd,add_sub_add_right_eq_sub] at hv'
  exact hv'

end
end Liouville.Interval
