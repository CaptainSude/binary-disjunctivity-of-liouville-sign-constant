import Liouville.PlainBridge
namespace Liouville.Interval
open Subgrid Finset
noncomputable section
variable {p H k : ℕ} (t : BlockPoint k p)

def digitRow (t : BlockPoint k p) (i : Fin k) := (t i).val

theorem hit_sum (hp : 0 < p) (H : ℕ) (F : (Fin k → ℕ) → ℝ) :
    ∑ n ∈ hits H t, F (fun i => (n i).val) =
      ∑ n ∈ gridSet H p (digitRow t), sample F p (digitRow t) (fun i => (n i).val) := by
  let e : BlockPoint k H → BlockPoint k (H/p+1) := fun n i =>
    ⟨(n i).val/p,Nat.lt_succ_of_le (Nat.div_le_div_right (n i).isLt.le)⟩
  have he (n : BlockPoint k H) (hn : n ∈ hits H t) (i : Fin k) :
      p*(e n i).val + digitRow t i = (n i).val := by
    unfold digitRow
    rw [← (mem_filter.mp hn).2 i]
    exact Nat.div_add_mod _ _
  apply sum_bij (fun n _ => e n)
  · exact fun n hn => mem_filter.mpr ⟨mem_univ _,fun i => by rw [he n hn]; exact (n i).isLt⟩
  · intro n hn m hm h
    funext i
    exact Fin.ext (by rw [← he n hn,← he m hm,h])
  · intro n hn
    let m : BlockPoint k H := fun i => ⟨_,(mem_filter.mp hn).2 i⟩
    refine ⟨m,mem_filter.mpr ⟨mem_univ _,fun i => ?_⟩,?_⟩
    · change (p*(n i).val + (t i).val)%p = _
      rw [add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (t i).isLt]
    funext i
    apply Fin.ext
    change (p*(n i).val + (t i).val)/p = _
    rw [add_comm,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt (t i).isLt,zero_add]
  exact fun n hn => congrArg F (funext (he n hn)).symm

theorem grid_count (H : ℕ) :
    (H/p)^k ≤ (gridSet H p (digitRow t)).card ∧
      (gridSet H p (digitRow t)).card ≤ (H/p+1)^k := by
  let e : BlockPoint k (H/p) → ↥(gridSet H p (digitRow t)) := fun n =>
    ⟨fun i => (n i).castSucc,mem_filter.mpr ⟨mem_univ _,fun i => by
      change p*(n i).val+(t i).val < H
      have hh := Nat.mul_le_mul_left p (Nat.succ_le_of_lt (n i).isLt)
      rw [Nat.mul_succ] at hh
      have := Nat.mul_div_le H p
      omega⟩⟩
  have he : Function.Injective e := by
    intro n m h
    funext i
    exact Fin.ext (congrArg (fun v => (v.val i).val) h)
  constructor
  · simpa only [Fintype.card_coe,BlockPoint,Fintype.card_fun,Fintype.card_fin] using
      Fintype.card_le_of_injective e he
  simpa only [Fintype.card_fun,Fintype.card_fin] using card_le_univ (gridSet H p (digitRow t))

theorem grid_ratio (hp : 0 < p) (hl : p ≤ H) {η : ℝ} (he : 0 < η)
    (hb : 8*(k:ℝ)*2^k ≤ η*(H/p:ℕ)) :
    |(p:ℝ)^k * (gridSet H p (digitRow t)).card - (H:ℝ)^k| ≤ η*(H:ℝ)^k := by
  let L := H/p
  have hh : 1 ≤ L := (Nat.le_div_iff_mul_le hp).mpr (by simpa using hl)
  have hL : 0 < (L:ℝ) := by exact_mod_cast (show 0 < L from hh)
  have hd := boundary_small hh hb
  unfold boundary at hd
  have hs : ((L:ℝ)+1)^k-(L:ℝ)^k ≤ η*(L:ℝ)^k := by
    rw [div_le_iff₀ (by positivity : 0 < (L:ℝ)^k)] at hd
    linarith [show 0 ≤ η*(L:ℝ)^k by positivity]
  have h₁ : (p:ℝ)^k * L^k ≤ (H:ℝ)^k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.mul_div_le H p) _
  have h₂ : (H:ℝ)^k ≤ (p:ℝ)^k*((L:ℝ)+1)^k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (Nat.lt_mul_div_succ H hp).le) _
  have h₃ : (L:ℝ)^k ≤ (gridSet H p (digitRow t)).card := by exact_mod_cast (grid_count t H).1
  have h₄ : ((gridSet H p (digitRow t)).card:ℝ) ≤ ((L:ℝ)+1)^k := by exact_mod_cast (grid_count t H).2
  have hm := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (p:ℝ)^k)
  have hx := mul_le_mul_of_nonneg_left h₁ he.le
  rw [abs_le]
  constructor
  · linarith only [h₂,hm,hx,mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ (p:ℝ)^k)]
  linarith only [h₁,hm,hx,mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ (p:ℝ)^k)]

end
end Liouville.Interval
