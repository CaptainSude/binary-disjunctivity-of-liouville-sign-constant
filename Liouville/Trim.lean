import Liouville.Smoothness

namespace Liouville.Subgrid
open Finset
noncomputable section

def mean {I : Type} (s : Finset I) (f : I → ℝ) := (∑ i ∈ s, f i) / s.card

theorem mean_abs {I : Type} (s : Finset I) (f : I → ℝ) (hf : ∀ i, |f i| ≤ 1) :
    |∑ i ∈ s, f i| ≤ s.card := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa only [nsmul_eq_mul,mul_one] using sum_le_card_nsmul s _ _ (fun i _ => hf i)

theorem trim {I : Type} {s t : Finset I} (h : s ⊆ t) (hs : 0 < s.card)
    (f : I → ℝ) (hf : ∀ i, |f i| ≤ 1) :
    |mean t f - mean s f| ≤ 2*(t.card-(s.card:ℝ))/s.card := by
  classical
  have ht : 0 < (t.card:ℝ) := by exact_mod_cast hs.trans_le (card_le_card h)
  have hp : 0 < (s.card:ℝ) := by exact_mod_cast hs
  have he := mean_abs (t \ s) f hf
  rw [card_sdiff_of_subset h,Nat.cast_sub (card_le_card h)] at he
  have ha : |mean t f| ≤ 1 := by
    rw [mean,abs_div,abs_of_pos ht,div_le_iff₀ ht,one_mul]
    exact mean_abs t f hf
  have eq : (mean t f - mean s f)*s.card =
      (∑ i ∈ t \ s, f i) - mean t f * (t.card-(s.card:ℝ)) := by
    have hu : mean t f * t.card = ∑ i ∈ t, f i := div_mul_cancel₀ _ ht.ne'
    have hv : mean s f * s.card = ∑ i ∈ s, f i := div_mul_cancel₀ _ hp.ne'
    linarith [sum_sdiff (f := f) h]
  rw [le_div_iff₀ hp,← abs_of_pos hp,← abs_mul,eq]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (card_le_card h)))]
  rw [abs_of_pos hp]
  linarith [mul_le_of_le_one_left ((abs_nonneg _).trans he) ha]

variable {k : ℕ}

def boxMean (N : ℕ) (F : (Fin k → ℕ) → ℝ) :=
  mean univ (fun x : Fin k → Fin N => F (fun i => (x i).val))

def sample (F : (Fin k → ℕ) → ℝ) (q : ℕ) (b : Fin k → ℕ) (x : Fin k → ℕ) :=
  F (fun i => q*x i + b i)

def gridSet (N q : ℕ) (b : Fin k → ℕ) :=
  univ.filter fun x : Fin k → Fin (N/q+1) => ∀ i, q*(x i).val+b i < N

def gridMean (N q : ℕ) (b : Fin k → ℕ) (F : (Fin k → ℕ) → ℝ) :=
  mean (gridSet N q b) (fun x => sample F q b (fun i => (x i).val))

def boundary (k H : ℕ) := 2*(((H:ℝ)+1)^k - (H:ℝ)^k)/(H:ℝ)^k

theorem grid_trim {N q : ℕ} (hq : q ≤ N) {b : Fin k → ℕ} (hb : ∀ i, b i < q)
    (F : (Fin k → ℕ) → ℝ) (hf : ∀ x, |F x| ≤ 1) (hp : 0 < q) :
    |gridMean N q b F - boxMean (N/q) (sample F q b)| ≤ boundary k (N/q) := by
  let H := N/q
  have hh : 0 < H := (floor_grid hp hq).1
  let e := fun x : Fin k → Fin H => fun i => (x i).castSucc
  have hi : Function.Injective e := by
    intro x y h
    exact funext fun i => Fin.ext (congrArg (@Fin.val (H+1)) (congrFun h i))
  let s := univ.image e
  have hs : s.card = H^k := by
    unfold s
    rw [card_image_of_injective _ hi,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  have sub : s ⊆ gridSet N q b := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    refine mem_filter.mpr ⟨mem_univ _,fun i => ?_⟩
    change q*(y i).val+b i < N
    have he := Nat.mul_le_mul_left q (Nat.succ_le_of_lt (y i).isLt)
    rw [Nat.mul_succ] at he
    have ht : q*H ≤ N := Nat.mul_div_le _ _
    have := hb i
    omega
  let g := fun x : Fin k → Fin (H+1) => sample F q b (fun i => (x i).val)
  have hm : mean s g = boxMean H (sample F q b) := by
    unfold mean s boxMean
    rw [sum_image hi.injOn,card_image_of_injective _ hi]
    rfl
  have ht := trim sub (by rw [hs]; positivity) g (fun _ => hf _)
  rw [hm,hs,Nat.cast_pow] at ht
  have hu : ((gridSet N q b).card:ℝ) ≤ ((H:ℝ)+1)^k := by
    have he := card_le_univ (gridSet N q b)
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at he
    exact_mod_cast he
  exact ht.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
end
end Liouville.Subgrid

namespace Liouville.Subgrid

theorem boundary_le (k H : ℕ) (hh : 1 ≤ H) :
    boundary k H ≤ (2*(k:ℝ)*2^k)/H := by
  have h : (1:ℝ) ≤ H := by exact_mod_cast hh
  have hp : 0 < (H:ℝ) := by linarith
  have he := abs_pow_sub_pow_le ((H:ℝ)+1) H k
  rw [abs_of_pos (by positivity : 0 < (H:ℝ)+1),abs_of_pos hp,
    max_eq_left (by linarith : (H:ℝ) ≤ H+1),add_sub_cancel_left,abs_one,one_mul] at he
  cases k with
  | zero => simp [boundary]
  | succ n =>
    rw [Nat.succ_sub_one] at he
    have hm := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ H+1)
      (by linarith : (H:ℝ)+1 ≤ 2*H) n
    rw [mul_pow] at hm
    have hs := (le_abs_self _).trans (he.trans
      (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)))
    unfold boundary
    rw [div_le_div_iff₀ (by positivity) hp,pow_succ (2:ℝ),pow_succ (H:ℝ)]
    rw [pow_succ (H:ℝ)] at hs
    have ht := mul_le_mul_of_nonneg_right hs hp.le
    linarith [show 0 ≤ ((n+1:ℕ):ℝ) * (2^n * (H:ℝ)^n) * H by positivity]

theorem boundary_small {k H : ℕ} {δ : ℝ} (hh : 1 ≤ H)
    (h : 8*(k:ℝ)*2^k ≤ δ*H) : boundary k H ≤ δ/4 := by
  have hp : 0 < (H:ℝ) := by exact_mod_cast (show 0 < H from hh)
  exact (boundary_le _ _ hh).trans ((div_le_iff₀ hp).mpr (by linarith))

end Liouville.Subgrid
