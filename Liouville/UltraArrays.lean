import Liouville.LimitOperator
import Liouville.Lags
namespace Liouville
open Filter Topology Residues
open scoped RealInnerProductSpace
noncomputable section

structure Windows where
  X : ℕ → ℕ
  large : ∀ n, 2 ≤ X n

namespace Windows
abbrev Rows := ℕ → ℕ → ℝ
variable (W : Windows)

theorem positive (n : ℕ) : 0 < mass (W.X n) (W.X n ^ 2) := by
  linarith [harm_lower (W.large n)]

def energy (f : Rows) (n : ℕ) := meanOn (W.X n) (fun t => f n t ^ 2)

def rows : Submodule ℝ Rows where
  carrier := {f | ∃ C : ℝ, ∀ᶠ n in atTop, W.energy f n ≤ C}
  zero_mem' := ⟨0,Eventually.of_forall fun n => by simp [energy,mean_const (W.positive n)]⟩
  add_mem' := by
    rintro f g ⟨A,ha⟩ ⟨B,hb⟩
    refine ⟨2*(A+B),?_⟩
    filter_upwards [ha,hb] with n hn hm
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add hn hm) (by norm_num : (0:ℝ) ≤ 2))
    unfold energy
    rw [← mean_add,← mean_mul]
    apply mean_mono (W.positive n)
    intro t _
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (f n t-g n t)]
  smul_mem' := by
    rintro c f ⟨A,ha⟩
    refine ⟨c^2*A,?_⟩
    filter_upwards [ha] with n hn
    simpa only [energy,Pi.smul_apply,smul_eq_mul,mul_pow,mean_mul] using
      mul_le_mul_of_nonneg_left hn (sq_nonneg c)

theorem mem_of_limit {f : Rows} {c : ℝ} (h : Tendsto (W.energy f) atTop (𝓝 c)) :
    f ∈ W.rows := ⟨c+1, (h.eventually (gt_mem_nhds (by linarith : c < c+1))).mono
      fun _ he => le_of_lt he⟩

def along := Ultrafilter.of (atTop : Filter ℕ)

def pair (f g : W.rows) (n : ℕ) := meanOn (W.X n) (fun t => f.val n t * g.val n t)

theorem pair_limit (f g : W.rows) : ∃ c, Tendsto (W.pair f g) (along : Filter ℕ) (𝓝 c) := by
  obtain ⟨A,ha⟩ := f.property
  obtain ⟨B,hb⟩ := g.property
  have h : ∀ᶠ n in atTop, W.pair f g n ∈ Set.Icc (-(A+B)) (A+B) := by
    filter_upwards [ha,hb] with n hn hm
    apply abs_le.mp
    apply (mean_abs (W.positive n) _).trans
    apply le_trans _ (add_le_add hn hm)
    unfold energy
    rw [← mean_add]
    apply mean_mono (W.positive n)
    intro t _
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (f.val n t + g.val n t),sq_nonneg (f.val n t - g.val n t)]
  have hu : (along.map (W.pair f g) : Filter ℝ) ≤ 𝓟 (Set.Icc (-(A+B)) (A+B)) := by
    rw [Ultrafilter.coe_map,le_principal_iff]
    exact (Ultrafilter.of_le atTop) h
  obtain ⟨c,_,hc⟩ := isCompact_Icc.ultrafilter_le_nhds _ hu
  exact ⟨c,hc⟩

def form (f g : W.rows) := (W.pair_limit f g).choose

theorem reads (f g : W.rows) : Tendsto (W.pair f g) (along : Filter ℕ) (𝓝 (W.form f g)) :=
  (W.pair_limit f g).choose_spec

def core : PreInnerProductSpace.Core ℝ W.rows where
  inner := W.form
  conj_inner_symm x y := by
    simp only [starRingEnd_apply,star_trivial]
    apply tendsto_nhds_unique (W.reads y x)
    convert W.reads x y using 1
    funext n
    simp only [pair,mul_comm]
  re_inner_nonneg x := by
    change 0 ≤ W.form x x
    apply ge_of_tendsto (W.reads x x)
    refine Eventually.of_forall fun n => ?_
    unfold pair meanOn weightedSum
    exact div_nonneg (Finset.sum_nonneg fun i _ =>
      mul_nonneg (by positivity) (mul_self_nonneg _)) (W.positive n).le
  add_left x y z := by
    apply tendsto_nhds_unique (W.reads _ _)
    convert (W.reads x z).add (W.reads y z) using 1
    funext n
    simp only [pair,Submodule.coe_add,Pi.add_apply,add_mul,mean_add]
  smul_left x y r := by
    simp only [starRingEnd_apply,star_trivial]
    apply tendsto_nhds_unique (W.reads _ _)
    convert (W.reads x y).const_mul r using 1
    funext n
    simp only [pair,Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,mul_assoc,mean_mul]

def space : LimitSpace W.rows W.form := realizeCore W.core

theorem inner_limit (f g : W.rows) {c : ℝ} (h : Tendsto (W.pair f g) atTop (𝓝 c)) :
    ⟪W.space.inc f,W.space.inc g⟫ = c := by
  rw [W.space.read]
  exact tendsto_nhds_unique (W.reads f g) (h.mono_left (Ultrafilter.of_le atTop))

end Windows
end
end Liouville
