import Liouville.Frozen
namespace Liouville.Residues.Cyclic
open Filter Topology Finset
noncomputable section

def testFlag (τ p : ℝ) := flag (p < τ) - flag (1-p < τ)

def keptAt (τ p : ℝ) (d : Label) := flag (p < τ ∧ d = 2) + flag (1-p < τ ∧ d = 1)

theorem kept_unit (τ p : ℝ) (d : Label) : |keptAt τ p d| ≤ 1 := by
  fin_cases d <;> simp +decide [keptAt,flag] <;> split_ifs <;> norm_num

theorem kept_orientation (τ p : ℝ) (d : Label) (b : Bit) :
    flag (matchProb b p < τ ∧ orient (decide (b = 0)) d = some false) +
    flag (1-matchProb b p < τ ∧ orient (decide (b = 0)) d = some true) = keptAt τ p d := by
  by_cases h : b = 0
  · fin_cases d <;> simp +decide [matchProb,h,orient,keptAt,flag]
  · fin_cases d <;> simp +decide [matchProb,h,orient,keptAt,flag,sub_sub_cancel,add_comm]

theorem drift_orientation (τ p a : ℝ) (b : Bit) :
    flag (matchProb b p < τ)*(matchProb b a - matchProb b p) +
      flag (1-matchProb b p < τ)*(matchProb b p - matchProb b a) = testFlag τ p*(a-p) := by
  by_cases h : b = 0 <;> simp only [matchProb,h,ite_true,ite_false,sub_sub_cancel,testFlag] <;> ring

namespace Frozen
variable {k W : ℕ} {w : Fin k → Bit} {X P : ℕ → ℕ} {η budget γ ε : ℝ}
    (F : Frozen w X P W η budget)

def retained (τ : ℝ) (n j : ℕ) := keptAt τ (F.G n j) (F.tape n j)
def deviation (τ : ℝ) (n j : ℕ) := testFlag τ (F.G n j)*(F.A n j-F.G n j)

theorem dev_unit (τ : ℝ) (n j : ℕ) : |F.deviation τ n j| ≤ 1 := by
  have ha : F.A n j ∈ Set.Icc (0:ℝ) 1 := F.predictor.unit _ _
  have hg := F.unit n j
  apply small_mul
  · unfold testFlag flag
    split_ifs <;> norm_num
  · rw [abs_le]
    constructor <;> linarith [ha.1,ha.2,hg.1,hg.2]

theorem kept_eq (τ : ℝ) (n : ℕ) : (F.sample n).kept τ =
    ∑ r, (F.sample n).wt r * (∑ i, F.retained τ n (F.site n r i)) := by
  unfold TileSample.kept TileSample.avg TileRow.kept
  apply sum_congr rfl
  intro r _
  apply congrArg ((F.sample n).wt r * ·)
  apply sum_congr rfl
  intro i _
  exact kept_orientation τ (F.G n (F.site n r i)) (F.tape n (F.site n r i)) (w i)

theorem drift_eq (τ : ℝ) (n : ℕ) : (F.sample n).drift τ =
    ∑ r, (F.sample n).wt r * (∑ i, F.deviation τ n (F.site n r i)) := by
  unfold TileSample.drift TileSample.avg TileRow.drift
  apply sum_congr rfl
  intro r _
  apply congrArg ((F.sample n).wt r * ·)
  apply sum_congr rfl
  intro i _
  exact drift_orientation τ (F.G n (F.site n r i)) (F.A n (F.site n r i)) (w i)

theorem kept_limit (hx : Tendsto X atTop atTop) (hg : GoodPath w ε P) (hk : 0 < k)
    (τ : ℝ) {c : ℝ} (hl : Tendsto (fun n => meanOn (X n) (F.retained τ n)) atTop (𝓝 c)) :
    Tendsto (fun n => (F.sample n).kept τ) atTop (𝓝 (k*c)) := by
  have h := sampled_limit hx hg hk F.hw (F.law hx hg) (F.retained τ)
    (fun n j => kept_unit _ _ _)
  simpa only [F.kept_eq,sub_add_cancel,zero_add] using h.add (hl.const_mul (k:ℝ))

theorem drift_limit (hx : Tendsto X atTop atTop) (hg : GoodPath w ε P) (hk : 0 < k)
    (τ : ℝ) {D : TileScale k W γ} (hp : ∀ᶠ n in atTop, Nonempty (F.Projection D n)) :
    Tendsto (fun n => (F.sample n).drift τ) atTop (𝓝 0) := by
  have h := sampled_limit hx hg hk F.hw (F.law hx hg) (F.deviation τ) (F.dev_unit τ)
  have hl := balanced_limit D.pos hx hg (F.deviation τ) (F.dev_unit τ) (by
    filter_upwards [hp] with n hn
    exact fun j => hn.some.orthogonal j (testFlag τ))
  simpa only [F.drift_eq,sub_add_cancel,zero_add,mul_zero] using h.add (hl.const_mul (k:ℝ))

end Frozen
end
end Liouville.Residues.Cyclic
