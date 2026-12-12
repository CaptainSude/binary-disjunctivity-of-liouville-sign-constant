import Liouville.ClearedDirection
namespace Liouville.Subgrid
open Finset Interval
noncomputable section
variable {k d B m : ℕ} {G : Type} [Group G] {S : System k G} {η L C : ℝ}

def removeConstant (y : Multi k d → ℝ) (t : ℝ) (a : Multi k d) :=
  y a - if a = 0 then t else 0

theorem remove_eval (y : Multi k d → ℝ) (t : ℝ) (z : Fin k → ℕ) :
    choosePoly (removeConstant y t) z = choosePoly y z - t := by
  have hz : chooseMonomial (0 : Multi k d) z = 1 := by simp [chooseMonomial]
  simp only [choosePoly,removeConstant,sub_mul,sum_sub_distrib,ite_mul,zero_mul,
    sum_ite_eq',mem_univ,if_true,hz,mul_one]

theorem remove_near (y : Multi k d → ℝ) (t : ℝ) {a : Multi k d} (ha : 1 ≤ deg a) :
    removeConstant y t a = y a := by
  have h : a ≠ 0 := by
    rintro rfl
    simp [deg] at ha
  simp [removeConstant,h]

def EqualSide (U : Fin B → Horizontal S d m C) (η L : ℝ) :=
  ∀ φ ∈ S.tests, ∃ haar : ℝ, ∀ H : ℕ, 0 < H → ∀ g ∈ S.paths,
    η/4 < |boxMean H (fun n => φ (g n)) - haar| →
    ∃ i : Fin B, ∃ y : Multi k d → ℝ,
      (∀ n, (U i).D.χ (g n) = choosePoly y n) ∧
      ∀ a, 1 ≤ deg a → Near (y a) (L/(H:ℝ)^deg a)

theorem EqualSide.list {U : Fin B → Horizontal S d m C}
    (h : EqualSide U η L) (hc : 0 ≤ C)
    (hdegree : ∀ g ∈ S.paths, ∀ i, ∃ c, (U i).Reads g c) :
    LeibmanList S (fun i => (U i).cleared hc) η L := by
  intro N hn g hg φ hφ
  obtain ⟨haar,hh⟩ := h φ hφ
  choose c hr using hdegree g hg
  refine ⟨haar,fun i a => clearing k d * c i a,?_,fun i => (U i).cleared_reads hc (hr i)⟩
  intro q hp hq b hb he
  have hpos : 0 < N/q := (Nat.le_div_iff_mul_le hp).mpr (by simpa using hq)
  have hg' : (fun z => g (fun j => q*z j + b j)) ∈ S.paths := by
    simpa only [add_comm] using S.change g hg b q hp
  obtain ⟨i,y,hy,hs⟩ := hh (N/q) hpos _ hg' he
  obtain ⟨_,t,ht⟩ := hr i
  refine ⟨i,removeConstant y t,fun z => ?_,fun a ha => ?_⟩
  · have hz := ht (fun j => q*z j + b j)
    have hy' := hy z
    rw [hy'] at hz
    push_cast at hz
    rw [poly_scale,remove_eval,hz,add_sub_cancel_left]
  rw [remove_near y t ha]
  exact hs a ha

end
end Liouville.Subgrid
