import Liouville.NilCatalogRows
namespace Liouville.NilCatalog
open Finset Filter Residues Residues.Cyclic Generated Fit Sliding Interval Subgrid
noncomputable section
attribute [local instance] OrbitCharts.metric OrbitCharts.compact OrbitCharts.inhabitedY

/-- One compact chart for each integer complexity budget. The projection
requirement realizes *finite* products inside larger budgets. -/
structure Family where
  A : ℕ → OrbitCharts
  M : ∀ c, MalcevModel (A c)
  live : ∀ c, (A c).paths.Nonempty
  K : ℕ → ℝ
  pos : ∀ c, 0 ≤ K c
  nested : ∀ c d, c ≤ d → (A c).family (K c) ⊆ (A d).family (K d)
  powers : ∀ (c n : ℕ) (R : ℝ), 0 ≤ R → ∃ e : ℕ, ∃ π : Fin n → (A e).Y → (A c).Y,
    (∀ p : Fin n → ℕ → (A c).Y, (∀ i, p i ∈ (A c).paths) →
      ∃ q ∈ (A e).paths, ∀ i t, π i (q t) = p i t) ∧
    ∀ x y, R * ∑ i, dist (π i x) (π i y) ≤ K e * dist x y

namespace Family
variable (D : Family)
def rows (c : ℕ) := (D.A c).family (D.K c)

theorem bound {c : ℕ} {f : Row} (h : f ∈ D.rows c) (i : ℕ) : |f i| ≤ 1 :=
  (D.A c).bound h i

def Contract {n : ℕ} (R : ℝ) (F : (Fin n → ℝ) → ℝ) :=
  (∀ x, |F x| ≤ 1) ∧ ∀ x y, |F x-F y| ≤ R*gap x y

theorem compose (c n : ℕ) (R : ℝ) (hr : 0 ≤ R) :
    ∃ e, ∀ F : (Fin n → ℝ) → ℝ, Contract R F →
      ∀ g : Fin n → Row, (∀ i, g i ∈ D.rows c) → (fun t => F (fun i => g i t)) ∈ D.rows e := by
  obtain ⟨e,π,hp,hd⟩ := D.powers c n (R*D.K c) (mul_nonneg hr (D.pos c))
  refine ⟨e,?_⟩
  intro F hf g hg
  unfold rows OrbitCharts.family at hg
  simp only [Set.mem_setOf_eq] at hg
  choose p hm f hl he using hg
  obtain ⟨q,hq,hu⟩ := hp p hm
  refine ⟨q,hq,fun x => F (fun i => f i (π i x)),⟨fun x => hf.1 _,?_⟩,?_⟩
  · intro x y
    apply (hf.2 _ _).trans
    have ht := sum_le_sum (s:=univ) fun i _ => (hl i).2 (π i x) (π i y)
    rw [← mul_sum] at ht
    apply (mul_le_mul_of_nonneg_left ht hr).trans
    rw [← mul_assoc]
    exact hd x y
  funext t
  simp only [Function.comp_apply,he,hu]

theorem tables {O : OrbitClass} {c : ℕ} (h : O.family ⊆ D.rows c) (n : ℕ) :
    ∃ e, (O.tables n).family ⊆ D.rows e := by
  obtain ⟨e,he⟩ := D.compose c n 2 (by norm_num)
  refine ⟨e,?_⟩
  rintro _ ⟨p,g,hg,rfl⟩
  exact he (realTable p) ⟨fun _ => clip_bound _,table_lip p⟩ g (fun i => h (hg i))
end Family
end
end Liouville.NilCatalog
