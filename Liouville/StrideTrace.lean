import Liouville.GridTotals
namespace Liouville.Interval
open Fit Finset Residues
noncomputable section
variable {x T p : ℕ}

theorem prefix_multiples (hp : 0 < p) (y : ℕ) (f g : Row) :
    (∑ i ∈ range y, f (i+1) * liftDiv p g (i+1)) =
    ∑ n ∈ range (y/p), f (p*(n+1))*g (n+1) := by
  unfold liftDiv
  simp only [mul_ite,mul_zero,← sum_filter]
  symm
  apply sum_bij (fun n _ => p*(n+1)-1)
  · intro n hn
    have ht := (Nat.le_div_iff_mul_le hp).mp (mem_range.mp hn : n+1 ≤ y/p)
    rw [Nat.mul_comm] at ht
    change p*(n+1) ≤ y at ht
    have h : 0 < p*(n+1) := by positivity
    rw [mem_filter,mem_range,Nat.sub_add_cancel h]
    exact ⟨by omega,dvd_mul_right _ _⟩
  · intro m _ n _ eq
    have h1 : 0 < p*(m+1) := by positivity
    have h2 : 0 < p*(n+1) := by positivity
    exact Nat.add_right_cancel (Nat.eq_of_mul_eq_mul_left hp (by omega : p*(m+1)=p*(n+1)))
  · intro i hi
    obtain ⟨hi,⟨m,hm⟩⟩ := mem_filter.mp hi
    have h0 : 0 < m := Nat.pos_of_mul_pos_left (show 0 < p*m by omega)
    refine ⟨m-1,?_,by rw [Nat.sub_add_cancel h0]; omega⟩
    apply mem_range.mpr
    rw [← Nat.succ_le_iff,Nat.succ_eq_add_one,Nat.sub_add_cancel h0,Nat.le_div_iff_mul_le hp,Nat.mul_comm,← hm]
    exact mem_range.mp hi
  · intro m _
    have h : 0 < p*(m+1) := by positivity
    rw [Nat.sub_add_cancel h,Nat.mul_div_cancel_left _ hp]

def offset (j : Index x T) (p : ℕ) := (j.val*T-1)/p
def size (j : Index x T) (p : ℕ) := (j.val*T-1+T)/p - offset j p
def ratio (j : Index x T) (p : ℕ) := (p:ℝ)*size j p/T
def subrow (j : Index x T) (p : ℕ) (f : Row) (n : Fin (size j p)) :=
  f (p*(offset j p+n.val+1))
def shiftRow (j : Index x T) (p : ℕ) (g : Row) (n : ℕ) :=
  g (offset j p+n+1)

theorem stride_sum (hp : 0 < p) (j : Index x T) (f g : Row) :
    (∑ i ∈ tile j, f (i+1)*liftDiv p g (i+1)) =
      ∑ n : Fin (size j p), subrow j p f n * shiftRow j p g n.val := by
  let a := j.val*T-1
  have he (u v : ℕ) (h : u ≤ v) (F : Row) :
      (∑ i ∈ Ico u v, F i) = (∑ i ∈ range v, F i) - ∑ i ∈ range u, F i := by
    rw [← Nat.Ico_zero_eq_range,← sum_Ico_consecutive _ (Nat.zero_le u) h,
      add_sub_cancel_left]
  rw [tile,he _ _ (Nat.le_add_right _ _),prefix_multiples hp,prefix_multiples hp,
    ← he _ _ (Nat.div_le_div_right (Nat.le_add_right _ _)),sum_Ico_eq_sum_range,← Fin.sum_univ_eq_sum_range]
  rfl

theorem ratio_le (hp : 0 < p) (hpt : p ≤ T) (j : Index x T) : ratio j p ≤ 2 := by
  have ht := hp.trans_le hpt
  rw [ratio,div_le_iff₀ (by positivity)]
  let a := j.val*T-1
  have hs := Nat.mul_div_le (a+T) p
  have hl := Nat.lt_mul_div_succ a hp
  rw [Nat.mul_succ] at hl
  have he : p*size j p ≤ 2*T := by
    change p*((a+T)/p-a/p) ≤ _
    rw [Nat.mul_sub]
    omega
  exact_mod_cast he

theorem trace_eq {a : ℝ} (s : Finset (Band a x)) (hx : 2 ≤ x) (f g : Row)
    (j : Index x T) (i : s) :
    trace s hx f g j i = ratio j (prime s i) *
      corr (subrow j (prime s i) f) (shiftRow j (prime s i) g) := by
  let p := prime s i
  change (p:ℝ) * ((∑ n ∈ tile j, f (n+1)*liftDiv p g (n+1))/((tile j).card:ℝ)) = _
  rw [stride_sum (prime_pos s i),tile,Nat.card_Ico,Nat.add_sub_cancel_left]
  unfold corr ratio
  by_cases h : size j p = 0
  · haveI : IsEmpty (Fin (size j p)) := by rw [h]; infer_instance
    change _ = (p:ℝ)*size j p/T * (_ / (size j p:ℝ))
    simp [h]
  have hh : (size j p:ℝ) ≠ 0 := by exact_mod_cast h
  unfold p at *
  field_simp

end
end Liouville.Interval
