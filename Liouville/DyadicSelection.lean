import Liouville.ScaleBounds
namespace Liouville.Residues
open Finset Filter
noncomputable section

/-- A direct consequence of the prime number theorem on (2^j, 2^(j+1)]. -/
def DyadicCount : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∃ J : ℕ, ∀ j ≥ J,
  ((2^j:ℕ):ℝ) ≤ C*j*(intervalPrimes (2^j)).card

def intervalScore {k : ℕ} (w : Fin k → Bit) (x P : ℕ) : ℝ :=
  (∑ p ∈ intervalPrimes P, meanOn x (signTest w p)) / (intervalPrimes P).card

structure Schedule (k : ℕ) (ε : ℝ) where
  C : ℝ
  J : ℕ
  D : ℕ
  blocks : ℕ
  nn : 0 ≤ C
  pos : 0 < J
  hd : 12*k+8 ≤ D
  he : 16 ≤ D*ε
  budget : 32*C*(((4*k:ℕ):ℝ)+7) < blocks * ε^2 / 8
  count : ∀ j ≥ J, ((2^j:ℕ):ℝ) ≤ C*j*(intervalPrimes (2^j)).card

theorem schedule_exists (pnt : DyadicCount) (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    Nonempty (Schedule k ε) := by
  obtain ⟨C,hC,J,hJ⟩ := pnt
  obtain ⟨D,hD⟩ := exists_nat_gt (16/ε)
  obtain ⟨b,hb⟩ := exists_nat_gt (8*(32*C*(((4*k:ℕ):ℝ)+7))/ε^2)
  refine ⟨⟨C,J+1,max D (12*k+8),b,hC,by omega,le_max_right _ _,?_,?_,
    fun j hj => hJ j (by omega)⟩⟩
  · exact ((div_lt_iff₀ he).mp hD).le.trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_left _ _)) he.le)
  · linarith [(div_lt_iff₀ (pow_pos he 2)).mp hb]

namespace Schedule
variable {k x s : ℕ} {ε : ℝ} (A : Schedule k ε)

def cutoff (s : ℕ) := 2^(A.D*2^(s*2^A.blocks))

theorem nonempty (j : ℕ) (hj : A.J ≤ j) : 0 < (intervalPrimes (2^j)).card := by
  by_contra! h
  have hc := A.count j hj
  rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,mul_zero] at hc
  exact (not_le_of_gt (by positivity)) hc

theorem fits (hx : A.cutoff s ≤ x) (j : ℕ) (hj : j ≤ s*2^A.blocks) : 2^(A.D*2^j) ≤ x :=
  (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
    (by decide) hj))).trans hx

def scales (w : Fin k → Bit) (hk : 0 < k) (he : 0 < ε) (hs : A.J ≤ s)
    (hx : A.cutoff s ≤ x) : PrimeScales w x ε where
  hk := hk
  hx := by
    have hd := A.hd
    exact le_trans (show 2 ≤ A.cutoff s from Nat.le_self_pow
      (Nat.ne_of_gt (Nat.mul_pos (by omega : 0 < A.D) (by positivity))) _) hx
  start := s
  blocks := A.blocks
  pos := A.pos.trans_le hs
  M j := primorial (2^j)
  C := A.C
  nonneg := A.nn
  budget := A.budget
  band j h := fullBand (by positivity) (A.nonempty j (hs.trans h.1))
  next j h := by
    rw [pow_succ (2:ℕ) j]
    exact full_product (by positivity) (A.nonempty j (hs.trans h.1))
  count j h := A.count j (hs.trans h.1)
  size j h := by
    rw [pow_succ (2:ℕ) j]
    exact (scale_limit (by positivity) A.hd A.he he (A.fits hx j h.2.le)).size
  code_shift j h := (scale_limit (by positivity) A.hd A.he he (A.fits hx j h.2.le)).code_shift
  edge j h := (scale_limit (by positivity) A.hd A.he he (A.fits hx j h.2.le)).edge
  shift j h := (scale_limit (by positivity) A.hd A.he he (A.fits hx j h.2.le)).shift

theorem select (w : Fin k → Bit) (hk : 0 < k) (he : 0 < ε) (hs : A.J ≤ s)
    (hx : A.cutoff s ≤ x) :
    ∃ j, s ≤ j ∧ j < s*2^A.blocks ∧ 0 < (intervalPrimes (2^j)).card ∧
    intervalScore w x (2^j) ≤ frequency w x + frequency (opposite w) x + ε := by
  obtain ⟨j,h,hj⟩ := (A.scales w hk he hs hx).select he
  have hn := A.nonempty j (hs.trans h.1)
  refine ⟨j,h.1,h.2,hn,?_⟩
  unfold intervalScore
  rw [← full_average (by positivity) hn]
  exact hj

theorem cutoff_gt (s : ℕ) : s < A.cutoff s := by
  have hd := A.hd
  have h : s ≤ s*2^A.blocks := Nat.le_mul_of_pos_right _ (by positivity)
  have hh : 2^(s*2^A.blocks) ≤ A.D*2^(s*2^A.blocks) :=
    Nat.le_mul_of_pos_left _ (by omega)
  exact (h.trans (Nat.lt_two_pow_self.le.trans hh)).trans_lt Nat.lt_two_pow_self

theorem growing (w : Fin k → Bit) (hk : 0 < k) (he : 0 < ε) (hx : A.cutoff A.J ≤ x) :
    ∃ j, A.J ≤ j ∧ 2^(A.D*2^j) ≤ x ∧ x < 2^(A.D*(2*2^j)^(2^A.blocks)) ∧
    0 < (intervalPrimes (2^j)).card ∧
    intervalScore w x (2^j) ≤ frequency w x + frequency (opposite w) x + ε := by
  let s := Nat.findGreatest (fun i => A.cutoff i ≤ x) x
  have hJ := (A.cutoff_gt A.J).le.trans hx
  have hs : A.J ≤ s := Nat.le_findGreatest (P := fun i => A.cutoff i ≤ x) hJ hx
  have hfit : A.cutoff s ≤ x :=
    Nat.findGreatest_spec (P := fun i => A.cutoff i ≤ x) hJ hx
  obtain ⟨j,hl,hu,hn,hscore⟩ := A.select w hk he hs hfit
  refine ⟨j,hs.trans hl,A.fits hfit j hu.le,?_,hn,hscore⟩
  rw [mul_comm 2 (2^j),← pow_succ,← pow_mul]
  change x < A.cutoff (j+1)
  by_contra! h
  have hh : j+1 ≤ s := Nat.le_findGreatest (P := fun i => A.cutoff i ≤ x)
    ((A.cutoff_gt _).le.trans h) h
  omega

end Schedule

theorem prime_step (pnt : DyadicCount) {k : ℕ} (hk : 0 < k) (w : Fin k → Bit)
    {ε : ℝ} (he : 0 < ε) :
    ∃ D R : ℕ, 0 < D ∧ 0 < R ∧ ∀ᶠ x in atTop, ∃ j : ℕ,
    2^(D*2^j) ≤ x ∧ x < 2^(D*(2*2^j)^R) ∧ 0 < (intervalPrimes (2^j)).card ∧
    intervalScore w x (2^j) ≤ frequency w x + frequency (opposite w) x + ε := by
  obtain ⟨A⟩ := schedule_exists pnt k he
  refine ⟨A.D,2^A.blocks,by have := A.hd; omega,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (A.cutoff A.J)] with x hx
  obtain ⟨j,_,hj⟩ := A.growing w hk he hx
  exact ⟨j,hj⟩

def GoodPath {k : ℕ} (w : Fin k → Bit) (ε : ℝ) (P : ℕ → ℕ) : Prop :=
  ∃ D R : ℕ, 0 < D ∧ 0 < R ∧ ∀ᶠ x in atTop,
    2^(D*P x) ≤ x ∧ x < 2^(D*(2*P x)^R) ∧ 0 < (intervalPrimes (P x)).card ∧
    intervalScore w x (P x) ≤ frequency w x + frequency (opposite w) x + ε

open Classical in
def selected {k : ℕ} (w : Fin k → Bit) (ε : ℝ) : ℕ → ℕ :=
  if h : ∃ P, GoodPath w ε P then h.choose else fun _ => 1

theorem selected_good (pnt : DyadicCount) {k : ℕ} (hk : 0 < k) (w : Fin k → Bit)
    {ε : ℝ} (he : 0 < ε) : GoodPath w ε (selected w ε) := by
  classical
  obtain ⟨D,R,hd,hr,h⟩ := prime_step pnt hk w he
  let Q (x j : ℕ) := 2^(D*2^j) ≤ x ∧ x < 2^(D*(2*2^j)^R) ∧
    0 < (intervalPrimes (2^j)).card ∧
    intervalScore w x (2^j) ≤ frequency w x + frequency (opposite w) x + ε
  have ex : ∃ P, GoodPath w ε P := by
    refine ⟨fun x => if hj : ∃ j, Q x j then 2^hj.choose else 1,D,R,hd,hr,?_⟩
    filter_upwards [h] with x hx
    change ∃ j, Q x j at hx
    rw [dif_pos hx]
    exact hx.choose_spec
  rw [selected,dif_pos ex]
  exact ex.choose_spec

theorem GoodPath.grows {k : ℕ} {w : Fin k → Bit} {ε : ℝ} {P : ℕ → ℕ}
    (h : GoodPath w ε P) : Tendsto P atTop atTop := by
  obtain ⟨D,R,_,_,hh⟩ := h
  apply tendsto_atTop.2
  intro m
  filter_upwards [hh,eventually_ge_atTop (2^(D*(2*m)^R))] with x hx hm
  by_contra! hlt
  exact hx.2.1.not_ge ((Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left D (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hlt.le) R))).trans hm)

end
end Liouville.Residues
