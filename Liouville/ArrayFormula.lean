import Liouville.MaskedClip
import Mathlib.Tactic.DeriveCountable

namespace Liouville.Generated
open Windows
noncomputable section

inductive Formula (K : Type)
  | atom (i : ℕ)
  | add (u v : Formula K)
  | mul (u v : Formula K)
  | scale (r : K) (u : Formula K)
  | cut (u : Formula K)
deriving Countable

variable (g : ℕ → Rows)

def eval {K : Type} (c : K → ℝ) : Formula K → Rows
  | .atom i => g i
  | .add u v => eval c u + eval c v
  | .mul u v => eval c u * eval c v
  | .scale r u => c r • eval c u
  | .cut u => fun n t => unitClip (eval c u n t)

def space : Submodule ℝ Rows where
  carrier := Set.range (eval g (id : ℝ → ℝ))
  zero_mem' := ⟨.scale 0 (.atom 0),by simp [eval]⟩
  add_mem' := by
    rintro _ _ ⟨u,rfl⟩ ⟨v,rfl⟩
    exact ⟨.add u v,rfl⟩
  smul_mem' := by
    rintro c _ ⟨u,rfl⟩
    exact ⟨.scale c u,rfl⟩

theorem clip_bound (x : ℝ) : |unitClip x| ≤ 1 :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem clip_fixed {x : ℝ} (h : |x| ≤ 1) : unitClip x = x := by
  rw [unitClip,min_eq_right (abs_le.mp h).2,max_eq_right (abs_le.mp h).1]

theorem clip_lip (x y : ℝ) : |unitClip x - unitClip y| ≤ |x-y| := by
  unfold unitClip
  apply (abs_max_sub_max_le_max _ _ _ _).trans
  simp only [sub_self,abs_zero,max_le_iff,abs_nonneg,true_and]
  exact (abs_min_sub_min_le_max _ _ _ _).trans (by simp)

def clipRow (x : Rows) : Rows := fun n t => unitClip (x n t)

theorem clip_mem {x : Rows} (hx : x ∈ space g) : clipRow x ∈ space g := by
  obtain ⟨u,rfl⟩ := hx
  exact ⟨.cut u,rfl⟩

theorem rational_mem (u : Formula ℚ) : eval g (fun q : ℚ => (q : ℝ)) u ∈ space g := by
  induction u with
  | atom i => exact ⟨.atom i,rfl⟩
  | add _ _ hu hv => exact (space g).add_mem hu hv
  | mul _ _ hu hv =>
    obtain ⟨u,hu⟩ := hu
    obtain ⟨v,hv⟩ := hv
    exact ⟨.mul u v,by simp only [eval,hu,hv]⟩
  | scale r _ hu => exact (space g).smul_mem (r:ℝ) hu
  | cut _ hu => exact clip_mem g hu

def Bounded (f : Rows) (C : ℝ) := ∀ n t, |f n t| ≤ C

theorem bounded (hg : ∀ i, Bounded (g i) 1) {f : Rows} (hf : f ∈ space g) :
    ∃ C : ℝ, 0 < C ∧ Bounded f C := by
  obtain ⟨u,rfl⟩ := hf
  induction u with
  | atom i => exact ⟨1,one_pos,hg i⟩
  | cut _ _ => exact ⟨1,one_pos,fun _ _ => clip_bound _⟩
  | add _ _ hu hv =>
    obtain ⟨A,ha,hu⟩ := hu
    obtain ⟨B,hb,hv⟩ := hv
    exact ⟨A+B,by positivity,fun n t => (abs_add_le _ _).trans (add_le_add (hu n t) (hv n t))⟩
  | mul _ _ hu hv =>
    obtain ⟨A,ha,hu⟩ := hu
    obtain ⟨B,hb,hv⟩ := hv
    refine ⟨A*B,by positivity,fun n t => ?_⟩
    rw [eval,Pi.mul_apply,Pi.mul_apply,abs_mul]
    exact mul_le_mul (hu n t) (hv n t) (abs_nonneg _) ha.le
  | scale r _ hu =>
    obtain ⟨A,ha,hu⟩ := hu
    refine ⟨(|r|+1)*A,by positivity,fun n t => ?_⟩
    simp only [eval,id,Pi.smul_apply,smul_eq_mul,abs_mul]
    exact mul_le_mul (by linarith) (hu n t) (abs_nonneg _) (by positivity)

def ball : Set (space g) := {x | Bounded x.val 1}

theorem convex_ball : Convex ℝ (ball g) := by
  intro x hx y hy a b ha hb hab n t
  simp only [Submodule.coe_add,Submodule.coe_smul_of_tower,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
  exact (add_le_add (mul_le_of_le_one_right ha (hx n t))
    (mul_le_of_le_one_right hb (hy n t))).trans_eq hab

theorem scale_ball (hg : ∀ i, Bounded (g i) 1) (x : space g) :
    ∃ r : ℝ, ∃ y ∈ ball g, x = r • y := by
  obtain ⟨C,hC,h⟩ := bounded g hg x.property
  refine ⟨C,C⁻¹ • x,?_,(smul_inv_smul₀ hC.ne' x).symm⟩
  intro n t
  simp only [Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,abs_mul,abs_inv,abs_of_pos hC]
  exact (inv_mul_le_iff₀ hC).mpr (by simpa using h n t)

end
end Liouville.Generated
