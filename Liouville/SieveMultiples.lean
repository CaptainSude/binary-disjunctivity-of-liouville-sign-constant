import Liouville.ShiftBridge
namespace Liouville.Sieve
open Finset
noncomputable section

def mark (p t : ℕ) : ℝ := if p ∣ t then 1 else 0

theorem multiples {d : ℕ} (hd : 0 < d) (x : ℕ) :
    ∑ i ∈ Ioc 0 x, mark d i = ((x/d:ℕ):ℝ) := by
  unfold mark
  rw [sum_boole]
  have he : ((Ioc 0 x).filter fun i => d ∣ i) = (Ioc 0 (x/d)).image (fun j => d*j) := by
    ext i
    constructor
    · intro hi
      obtain ⟨h,⟨j,rfl⟩⟩ := mem_filter.mp hi
      obtain ⟨hl,hu⟩ := mem_Ioc.mp h
      exact mem_image.mpr ⟨j,mem_Ioc.mpr ⟨Nat.pos_of_mul_pos_left hl,
        (Nat.le_div_iff_mul_le hd).mpr (by rwa [Nat.mul_comm])⟩,rfl⟩
    intro hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hj
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by positivity,by
      rw [Nat.mul_comm]; exact (Nat.le_div_iff_mul_le hd).mp hu⟩,dvd_mul_right _ _⟩
  rw [he,card_image_of_injective _ (mul_right_injective₀ hd.ne'),Nat.card_Ioc,Nat.sub_zero]

theorem floor_upper {d : ℕ} (hd : 0 < d) (x : ℕ) :
    ((x/d:ℕ):ℝ) ≤ x*(1/(d:ℝ)) := by
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  exact_mod_cast Nat.div_mul_le_self x d

theorem floor_lower {d : ℕ} (hd : 0 < d) (x : ℕ) :
    x*(1/(d:ℝ))-1 ≤ ((x/d:ℕ):ℝ) := by
  rw [← mul_div_assoc,mul_one,sub_le_iff_le_add,div_le_iff₀' (by positivity)]
  exact_mod_cast (Nat.lt_mul_div_succ x hd).le

theorem local_multiples {p H : ℕ} (hp : 0 < p) (hh : p ≤ H) (x : ℕ) :
    ∑ t ∈ Ioc x (x+H), mark p t ≤ 2*H*(1/(p:ℝ)) := by
  have he := sum_Ioc_consecutive (mark p) (Nat.zero_le x) (Nat.le_add_right x H)
  rw [multiples hp,multiples hp] at he
  have hu := floor_upper hp (x+H)
  rw [Nat.cast_add] at hu
  have hc : 1 ≤ H*(1/(p:ℝ)) := by
    rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast hh
  linarith only [hc,hu,he,floor_lower hp x]

end
end Liouville.Sieve
