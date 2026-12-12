import Liouville.TowerBuild
namespace Liouville.Tower
open Finset
noncomputable section
open scoped Classical
variable {I G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
  {D : Network ℝ I G} {Pr : Finset ℕ} {p L K τ ε e : ℝ} {Y : ℕ}

def tuples (A B : Finset ℝ) (Pr : Finset ℕ) (p : ℝ) :=
  ((A ×ˢ B) ×ˢ (Pr ×ˢ Pr)).filter fun w =>
    |(w.2.1:ℝ)*w.1.1 - w.2.2*w.1.2| ≤ p/10

def Expansion (S : Finset ℝ) (Y : ℕ) (Pr : Finset ℕ) (p K e : ℝ) :=
  ∀ A ⊆ S, ∀ B ⊆ S, ((tuples A B Pr p).card:ℝ) ≤
    K*A.card*B.card*(Pr.card:ℝ)^2/Y + e*max (A.card:ℝ) B.card*(Pr.card:ℝ)^2

namespace Model.Region
variable {M : Model P Γ} (A : M.Region D Y Pr p L ε)

include A

/-- Orient the tuple from B to C. The two orientations have opposite
strict prime inequalities, so even crossing edges inject into a single
tuple set. This also applies to overlapping vertex sets. -/
theorem between_le_tuples (B C : Finset ℝ) :
    (D.between B C).card ≤ (tuples B C Pr p).card := by
  let f := fun i => if D.src i ∈ B ∧ D.dst i ∈ C then
      ((D.src i,D.dst i),(D.p i,D.q i)) else ((D.dst i,D.src i),(D.q i,D.p i))
  apply card_le_card_of_injOn f
  · intro i hi
    obtain ⟨he,hm⟩ := mem_filter.mp hi
    obtain ⟨hp,hq⟩ := A.labels i he
    unfold f
    split
    · rename_i h
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr h,mem_product.mpr ⟨hp,hq⟩⟩,
        A.narrow i he⟩
    rename_i h
    have hd := A.narrow i he
    rw [abs_sub_comm] at hd
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr (hm.resolve_left h),
      mem_product.mpr ⟨hq,hp⟩⟩,hd⟩
  intro i hi j hj he
  have hi' := (mem_filter.mp hi).1
  have hj' := (mem_filter.mp hj).1
  have h₁ := A.ordered i hi'
  have h₂ := A.ordered j hj'
  unfold f at he
  split at he <;> split at he <;> simp only [Prod.mk.injEq] at he
  · exact A.distinct i hi' j hj' he.1.1 he.1.2 he.2.1 he.2.2
  · omega
  · omega
  exact A.distinct i hi' j hj' he.1.2 he.1.1 he.2.2 he.2.1

theorem links_le_tuples (B : Part D) :
    B.links.card ≤ (tuples B.verts B.verts Pr p).card := by
  refine le_trans (card_le_card ?_) (A.between_le_tuples _ _)
  exact fun i hi => mem_filter.mpr ⟨B.esub hi,Or.inl (B.endpoints i hi)⟩

theorem inner_expansion (hn : 0 < Pr.card) (he : 0 ≤ e)
    (hex : Expansion D.vertices Y Pr p K e) (B : Part D) :
    B.density ((Pr.card:ℝ)^2) ≤ K*B.mass Y + e := by
  have hc := (Nat.cast_le.mpr (A.links_le_tuples B)).trans
    (hex B.verts B.vsub B.verts B.vsub)
  rw [max_self] at hc
  unfold Part.density Part.mass
  by_cases hz : B.verts.card = 0
  · simpa [hz] using he
  have hp : 0 < B.verts.card := Nat.pos_of_ne_zero hz
  rw [div_le_iff₀ (by positivity)]
  exact hc.trans_eq (by ring)

theorem cross_expansion (hv : (D.vertices.card:ℝ) ≤ 2*Y) (he : 0 ≤ e)
    (hex : Expansion D.vertices Y Pr p K e)
    (B C : Finset ℝ) (hb : B ⊆ D.vertices) (hc : C ⊆ D.vertices) :
    ((D.between B C).card:ℝ) ≤ K*B.card*C.card*(Pr.card:ℝ)^2/Y +
      2*e*Y*(Pr.card:ℝ)^2 := by
  have hu : max (B.card:ℝ) C.card ≤ 2*Y :=
    (max_le (Nat.cast_le.mpr (card_le_card hb)) (Nat.cast_le.mpr (card_le_card hc))).trans hv
  refine le_trans ((Nat.cast_le.mpr (A.between_le_tuples B C)).trans (hex B hb C hc)) ?_
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hu he).trans_eq (by ring)) (sq_nonneg _))

theorem growth (hy : 0 < Y) (hn : 0 < Pr.card) (hv : (D.vertices.card:ℝ) ≤ 2*Y)
    (hk : 0 < K) (he : 0 ≤ e) (ht : e ≤ τ/4)
    (hex : Expansion D.vertices Y Pr p K e) :
    Growth D Y ((Pr.card:ℝ)^2) (2*K) τ (4*e*Y*(Pr.card:ℝ)^2) := by
  refine ⟨hv,?_,?_⟩
  · intro B
    apply (A.inner_expansion hn he hex B).trans
    exact add_le_add (mul_le_mul_of_nonneg_right (by linarith)
      (by unfold Part.mass; positivity)) ht
  intro B C hb hc
  apply (A.cross_expansion hv he hex B C hb hc).trans
  refine add_le_add (div_le_div_of_nonneg_right ?_ (Nat.cast_pos.mpr hy).le) ?_
  · gcongr
    linarith
  gcongr
  norm_num
end Model.Region
end
end Liouville.Tower
