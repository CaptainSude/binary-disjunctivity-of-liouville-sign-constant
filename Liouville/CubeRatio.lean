import Liouville.CubeRounding
namespace Liouville.Interval
open Finset Filter Residues
noncomputable section
variable {d L T p x : ℕ}

def cubeCount (d L : ℕ) : ℝ := Fintype.card (Box d L)
def margin (d : ℕ) : ℕ := edgeFactor d * (d+2)

theorem ratio_arith {A B δ : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hd : 0 ≤ δ) (hu : δ ≤ 1/2) (h : A ≤ B+δ*A) (k : B ≤ A+δ*B) :
    |B-A| ≤ 2*δ*A := by
  have hba : B ≤ 2*A := by nlinarith
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

theorem cube_ratio (d : ℕ) (hp : 0 < p) (ht : T ≤ p*L+p) (hl : p*L ≤ T+p)
    {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1/2) (hT : 0 < T) (hL : 0 < L)
    (ha : (margin d:ℝ)*p ≤ δ*T) (hb : (margin d:ℝ) ≤ δ*L) :
    |cubeCount d L * (p:ℝ)^(d+1) - cubeCount d T| ≤ 2*δ*cubeCount d T := by
  unfold cubeCount
  apply ratio_arith (by positivity) (by positivity) hd.le hu
  · apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < T)
    have h : (Fintype.card (Box d T):ℝ)*T ≤
        Fintype.card (Box d L)*(p:ℝ)^(d+1)*T +
        (margin d:ℝ)*p*Fintype.card (Box d T) := by
      have he := (interior_loss d T ((d+2)*p) hT).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_right T (div_interior hp ht d)) _)
      rw [← mul_assoc (edgeFactor d)] at he
      exact_mod_cast he
    linarith [mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg (α := ℝ) (Fintype.card (Box d T)))]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < L)
  have h : (Fintype.card (Box d L):ℝ)*L ≤
      (interior d L (d+2)).card*(L:ℝ) + (margin d:ℝ)*Fintype.card (Box d L) := by
    exact_mod_cast interior_loss d L (d+2) hL
  have hm : ((interior d L (d+2)).card:ℝ)*(p:ℝ)^(d+1) ≤ Fintype.card (Box d T) := by
    exact_mod_cast mul_interior hp hl d
  have he := mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg (α := ℝ) (Fintype.card (Box d L)))
  linarith only [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (p:ℝ)^(d+1)),
    mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (p:ℝ)^(d+1)),
    mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α := ℝ) L)]

theorem size_round (j : Index x T) (hp : 0 < p) :
    T ≤ p*size j p+p ∧ p*size j p ≤ T+p := by
  let a := j.val*T-1
  have ht := Nat.mul_div_le (a+T) p
  have hu := Nat.lt_mul_div_succ (a+T) hp
  have hv := Nat.mul_div_le a p
  have hw := Nat.lt_mul_div_succ a hp
  have hm := Nat.div_le_div_right (c := p) (Nat.le_add_right a T)
  have hn := Nat.mul_le_mul_left p hm
  rw [Nat.mul_succ] at hu hw
  change T ≤ p*((a+T)/p-a/p)+p ∧ p*((a+T)/p-a/p) ≤ T+p
  rw [Nat.mul_sub]
  omega

theorem uniform_ratio {a b δ : ℝ} (ha : 0 < a) (hab : 9*a ≤ b)
    (hd : 0 < δ) (hu : δ ≤ 1/2) (d i : ℕ) :
    ∀ᶠ x : ℕ in atTop, ∀ (j : Index x (width a b (i+1) x)) (p : Band a x),
      |cubeCount d (size j p.val) * (p.val:ℝ)^(d+1) - cubeCount d (width a b (i+1) x)| ≤
        2*δ*cubeCount d (width a b (i+1) x) := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((margin d:ℝ)/δ)
  have hn : (margin d:ℝ) ≤ δ*N := by rw [mul_comm]; exact ((div_lt_iff₀ hd).mp hN).le
  filter_upwards [stride_room ha hab,(tendsto_nat_floor_atTop.comp (radius_grows ha)).eventually (eventually_ge_atTop 1),(tendsto_nat_floor_atTop.comp
    (radius_grows (by positivity : 0 < 2*a))).eventually (eventually_ge_atTop N)] with x hx hpos h
  intro j p
  have hp := (logBand_mem.mp p.property).1.pos
  have ht : positiveLen (2*a) x * p.val ≤ width a b (i+1) x := by
    have he := (band_le_cap p).trans ((Nat.le_mul_of_pos_right _ (show 0 < blockLen a x from hpos)).trans (hx.trans (width_base a b i x)))
    rw [width,pow_succ,← mul_assoc,mul_comm _ (positiveLen (2*a) x)]
    exact Nat.mul_le_mul_left _ he
  have hl := size_room j hp ht
  have hN' : N ≤ positiveLen (2*a) x := le_trans h (le_max_right _ _)
  exact cube_ratio d hp (size_round j hp).1 (size_round j hp).2 hd hu (width_pos _ _ _ _)
    ((len_pos _ _).trans_le hl)
    ((mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg p.val)).trans (by
      rw [mul_assoc,← Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ((Nat.mul_le_mul_right _ hN').trans ht)) hd.le))
    (hn.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hN'.trans hl)) hd.le))

end
end Liouville.Interval
