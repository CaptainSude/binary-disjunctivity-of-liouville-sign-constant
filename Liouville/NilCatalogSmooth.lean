import Liouville.NilCatalogBinary
namespace Liouville.NilCatalog
open Finset Filter Residues Residues.Cyclic Generated Fit Sliding Interval Subgrid
noncomputable section
attribute [local instance] OrbitCharts.metric OrbitCharts.compact OrbitCharts.inhabitedY

namespace Family
variable (D : Family)
def Clocks :=
  ∀ δ : ℝ, 0 < δ → ∃ d, ∀ L c : ℕ, ∃ u ∈ D.rows d, ∃ v ∈ D.rows d,
    ∀ t < L, u t = 1-ramp L c δ t ∧ v t = ramp L c δ t

def Shifts := ∀ d, ∀ a ∈ D.rows d, ∀ c : ℕ, ∃ b ∈ D.rows d, ∀ t ≥ c, b t = a (t-c)

def DirectInput (k : ℕ) :=
  ∀ d, ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
    ∀ L, ∀ a ∈ D.rows d, SmoothDirect k L a ε C

theorem smoothed (h : D.Clocks) (hb : D.Shifts) (d : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ e, ∀ L c : ℕ, ∀ a ∈ D.rows d, ∀ b ∈ D.rows d, ∃ g ∈ D.rows e,
      ∀ t < L, g t = soften L c δ a b t := by
  obtain ⟨i,hi⟩ := h _ hd
  obtain ⟨j,hj⟩ := D.product i d
  obtain ⟨e,he⟩ := D.combine j j 1
  refine ⟨e,?_⟩
  intro L c a ha b hq
  obtain ⟨u,hu,v,hv,hl⟩ := hi L c
  obtain ⟨b',hq',ht⟩ := hb d b hq c
  refine ⟨_,he _ (hj _ hu _ ha) _ (hj _ hv _ hq') 1 abs_one,?_⟩
  intro t hm
  obtain ⟨h₁,h₂⟩ := hl t hm
  have ht' : ramp L c δ t * b' t = ramp L c δ t * b (t-c) := by
    by_cases hh : c ≤ t
    · rw [ht t hh]
    simp [ramp,Nat.sub_eq_zero_of_le (show t+1 ≤ c by omega)]
  rw [update,Pi.mul_apply,Pi.mul_apply,h₁,h₂,one_mul,ht',soften]
  apply clip_fixed
  have h₃ : 0 ≤ ramp L c δ t := le_min zero_le_one (by positivity)
  have h₄ : ramp L c δ t ≤ 1 := min_le_left _ _
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr h₄),abs_of_nonneg h₃]
  linarith only [mul_le_of_le_one_right (sub_nonneg.mpr h₄) (D.bound ha t),
    mul_le_of_le_one_right h₃ (D.bound hq (t-c))]

def system (d : ℕ) := (D.A d).sequences (D.pos d)

theorem smooth {k : ℕ} (h : D.Clocks) (hb : D.Shifts) (hd : D.DirectInput k) (d : ℕ) :
    SmoothClass k (D.system d) := by
  intro ε he
  obtain ⟨e,hm⟩ := D.smoothed h hb d (by unfold cutWidth; positivity : 0 < cutWidth ε)
  obtain ⟨C,hc,hh⟩ := hd e _ (half_pos he)
  refine ⟨C,hc,?_⟩
  intro L c a ha b hq f
  obtain ⟨g,hg,ht⟩ := hm L c a ha b hq
  have hx : Interval.corr f (soften L c (cutWidth ε) a b) = Interval.corr f g := by
    unfold Interval.corr
    congr 1
    exact sum_congr rfl fun i _ => by rw [ht _ i.isLt]
  rw [hx]
  exact hh _ _ hg f
end Family
end
end Liouville.NilCatalog
