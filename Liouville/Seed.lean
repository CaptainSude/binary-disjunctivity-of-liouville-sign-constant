import Liouville.BandSize
import Liouville.Agreement
import Liouville.Digits

namespace Liouville.Residues
open Finset
noncomputable section

theorem sign_abs (n : ℕ) : |sign n| = 1 := by simp [sign,abs_pow]

theorem partial_bound {D g : ℕ → ℝ}
    (hg : ∀ n, |g n| ≤ 1) (n : ℕ) : |partialTest D g n| ≤ 1 := by
  unfold partialTest
  exact (abs_abs_sub_abs_le_abs_sub _ _).trans (by simpa using hg n)

/-- Finite data for recovering the seed correlation on count j. The field
representing the sign correlation is unnormalized in the count variable. -/
structure SeedWindow (j : ℕ) (m d corr ε : ℝ) where
  I : Type
  [fi : Fintype I]
  [di : DecidableEq I]
  B : ℕ
  X : ℕ
  Y : ℕ
  p : I → ℕ
  band : BandSize p B j
  coprime : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j)
  mass_pos : 0 < mass X Y
  size : 1/(B:ℝ) ≤ ε
  period : (1/((X:ℝ)+1)) * (∏ j, p j : ℕ) ≤ mass X Y * ε
  D : ℕ → ℝ
  g : ℕ → ℝ
  valid : ∀ n, D n = 0 ∨ D n = sign n
  bounded : ∀ n, |g n| ≤ 1
  coverage : mass X Y * (m-ε) ≤ weightedSum X Y (fun n => |D n|)
  distance : weightedSum X Y (fun n => |D n - g n|) ≤ mass X Y * (d+ε)
  compression : Compression B X Y D g ε
  representative : weightedSum X Y (fun n => sign n * g n * indicator p j n) ≤
    mass X Y * (rowMean p j 0 * corr + ε)

namespace SeedWindow
attribute [local instance] fi di Compression.ft Compression.fn
variable {j : ℕ} {m d corr ε : ℝ} (W : SeedWindow j m d corr ε)

theorem length : 0 < W.B := lt_of_lt_of_le (by decide : 0 < 2) W.band.length

theorem shift : (1/((W.X:ℝ)+1)) * ((2*W.B:ℕ):ℝ) ≤ mass W.X W.Y * ε :=
  (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr W.band.product) (by positivity)).trans W.period


def A := W.compression.book W.p W.band.pos j
def code := W.compression.encode

def value := weightedSum W.X W.Y (fun n => W.A.score (W.code n)
  (actualBlock W.p W.B n)) / mass W.X W.Y

theorem upper (he : 0 ≤ ε) :
    W.value ≤ rowMean W.p j 0 * (corr - (m-d)) + 5*ε := by
  let V := partialTest W.D W.g
  let M := mass W.X W.Y
  let q := rowMean W.p j 0
  have hq : 0 ≤ q := (floorMass_pos j).le.trans W.band.lower
  have hq1 : q ≤ 1 := by
    letI : Nonempty (Rows W.p) := ⟨fun k => ⟨0,W.band.pos k⟩⟩
    have hN : 0 < (Fintype.card (Rows W.p):ℝ) := by exact_mod_cast Fintype.card_pos
    apply (div_le_iff₀ hN).mpr
    have hb (x : Rows W.p) : event j (fun k => (x k).val = 0) ≤ 1 := by
      unfold event flag; split <;> norm_num
    have hs := sum_le_sum (s := univ) (fun x _ => hb x)
    rw [sum_const,card_univ,nsmul_eq_mul,mul_one] at hs
    rwa [one_mul]
  have hv : M * (m-d-2*ε) ≤ weightedSum W.X W.Y V := by
    have ht : weightedSum W.X W.Y V = weightedSum W.X W.Y (fun n => |W.D n|) -
        weightedSum W.X W.Y (fun n => |W.D n-W.g n|) := by
      simp only [V,partialTest,weightedSum,mul_sub,sum_sub_distrib]
    rw [ht]
    unfold M
    linarith [W.coverage,W.distance]
  have hs : weightedSum W.X W.Y (single W.p j V) + weightedSum W.X W.Y V * q ≤
      weightedSum W.X W.Y (fun n => sign n * W.g n * indicator W.p j n) := by
    unfold weightedSum
    rw [sum_mul,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have hn : 0 ≤ indicator W.p j (i+1) := nn _
    have hl : V (i+1) ≤ sign (i+1)*W.g (i+1) := partial_sign (sign_abs _) (W.valid _)
    rw [mul_assoc,← mul_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold single q
    linarith [mul_le_mul_of_nonneg_right hl hn]
  have ht := score_error W.p W.band.pos W.band.short W.length W.A j (fun _ _ => rfl) V
    (partial_bound W.bounded) W.code ε (W.compression.coding W.p W.band.pos j) W.X W.Y
  unfold value
  apply (div_le_iff₀ W.mass_pos).mpr
  have hb := mul_le_mul_of_nonneg_right hv hq
  have hu := mul_le_mul_of_nonneg_left hq1 (mul_nonneg W.mass_pos.le he)
  unfold M q at *
  linarith [W.representative, W.shift,(abs_le.mp ht).2]

def coded (he : 0 ≤ ε) : CodedWindow j W.value ε where
  I := W.I
  C := W.compression.T × W.compression.N
  B := W.B
  X := W.X
  Y := W.Y
  p := W.p
  A := W.A
  code := W.code
  pos := W.band.pos
  coprime := W.coprime
  short := W.band.short
  length := W.length
  test_eq := fun _ _ => rfl
  mass_pos := W.mass_pos
  cost := W.compression.price W.p W.band.pos j
  size := W.size
  collisions := W.band.collision.trans W.size
  period := W.period
  approximation := by simpa only [value,sub_self,abs_zero] using he

theorem recover
    (windows : ∀ δ : ℝ, 0 < δ → Nonempty (SeedWindow j m d corr δ)) :
    m - d ≤ corr := by
  by_contra! h
  let gap := floorMass j*(m-d-corr)
  have hg : 0 < gap := mul_pos (floorMass_pos j) (sub_pos.mpr h)
  let u := min (gap/20) (1/2)
  have hp : 0 < u := lt_min (by positivity) (by norm_num)
  have hu : u ≤ 1/2 := min_le_right _ _
  have hl : u ≤ gap/20 := min_le_left _ _
  obtain ⟨S⟩ := windows (u^2) (by positivity)
  have he := (S.coded (sq_nonneg u)).estimate (t := -u)
    (by rwa [abs_neg,abs_of_nonneg hp.le])
  have hs : S.value ≤ -gap + 5*u^2 := by
    unfold gap
    linarith [S.upper (sq_nonneg u),
      mul_le_mul_of_nonneg_right S.band.lower (sub_pos.mpr h).le]
  have hsmall : S.value ≤ -10*u := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hsmall hp.le]
end SeedWindow
end
end Liouville.Residues
