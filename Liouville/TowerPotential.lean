import Liouville.TowerGraph
namespace Liouville.Tower
open Finset LocalSieve
noncomputable section
variable {G : Type} [Group G] {Γ : Subgroup G} {a b M r : ℕ} {g h : ℝ → G}

variable {T i : ℕ} {ξ δ δ' c K τ w w' : ℝ}

def potential (T i : ℕ) (c w δ : ℝ) := ((T:ℝ)+i)*c*w ≤ T*δ^2

theorem threshold (ht : 0 < T) (hc : 0 < c) (hk : 0 < K) (hw : 0 ≤ w)
    (hp : potential T i c w δ) (hτ : 2*K*τ ≤ c)
    (hd : 0 < δ) (hex : δ ≤ K*w + τ/4) (hb : τ/2 ≤ δ) :
    τ ≤ δ := by
  have hv : c*w ≤ δ^2 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (T:ℝ))
    unfold potential at hp
    linarith only [hp,show 0 ≤ (i:ℝ)*c*w by positivity]
  apply le_of_mul_le_mul_left _ (show 0 < 2*K*δ by positivity)
  linarith only [mul_le_mul_of_nonneg_right hτ hd.le,
    mul_le_mul_of_nonneg_left (show δ ≤ 2*K*w by linarith) hc.le,
    mul_le_mul_of_nonneg_left hv hk.le]

theorem spend (hi : i+1 ≤ T) (he : 0 ≤ ξ) (ht : 4*(T:ℝ)*ξ ≤ 1) :
    (T:ℝ)+i ≤ (1-ξ)^2*(T+(i:ℝ)+1) := by
  have hl : (i:ℝ)+1 ≤ T := by exact_mod_cast hi
  linarith only [ht,mul_le_mul_of_nonneg_right hl he,
    mul_nonneg (sq_nonneg ξ) (show 0 ≤ (T:ℝ)+i+1 by positivity)]

theorem potential.lift (hp : potential T (i+1) c w δ) (hi : i+1 ≤ T)
    (he : 0 ≤ ξ) (ht : 4*(T:ℝ)*ξ ≤ 1) (hc : 0 < c)
    (hd : 0 < δ) (hw : 0 ≤ w) (hs : w' ≤ w) (hu : (1-ξ)*δ ≤ δ') :
    potential T i c w' δ' := by
  have ha : (1:ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by omega)
  have hh : 0 ≤ 1-ξ := by nlinarith
  have hb := pow_le_pow_left₀ (mul_nonneg hh hd.le) hu 2
  unfold potential at *
  rw [Nat.cast_succ] at hp
  linarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ ((T:ℝ)+i)*c by positivity),
    mul_le_mul_of_nonneg_right (spend hi he ht) (show 0 ≤ c*w by positivity),
    mul_le_mul_of_nonneg_left hp (sq_nonneg (1-ξ)),
    mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) T)]
end
end Liouville.Tower
