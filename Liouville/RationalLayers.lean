import Liouville.LayerChoice
import Liouville.FixedGroups
namespace Liouville.Generated.Basis
open Filter Topology Windows Residues
noncomputable section
variable (P : Basis) (hm : MertensInput) (depth : ℕ → ℕ)

theorem selected_le (i : ℕ) : space (P.selected depth i) ≤ space P.g := by
  apply space_inclusion
  intro k
  unfold selected
  split
  · exact ⟨.atom k,rfl⟩
  · exact (space P.g).zero_mem

theorem selected_bound (i k : ℕ) : Bounded (P.selected depth i k) 1 := by
  unfold selected
  split
  · exact P.bound k
  · intro n t; simp

def generator (i m : ℕ) : space P.g :=
  ⟨_,P.selected_le depth i (seq (P.selected depth i) m).property⟩

theorem generator_mem (i m : ℕ) : P.generator depth i m ∈ P.data.B :=
  seq_mem (P.selected depth i) m

def samples (i : ℕ) := Set.range fun m => P.inc hm (P.generator depth i m)

theorem samples_sub (i : ℕ) : P.samples hm depth i ⊆ P.source hm (P.levels depth) i := by
  rintro _ ⟨m,rfl⟩
  exact ⟨_,⟨(seq (P.selected depth i) m).property,P.generator_mem depth i m⟩,rfl⟩

theorem dist_uniform (x y : space P.g) {ε : ℝ} (he : 0 ≤ ε)
    (h : ∀ n t, |x.val n t-y.val n t| ≤ ε) : dist (P.inc hm x) (P.inc hm y) ≤ ε := by
  rw [dist_eq_norm]
  apply le_of_sq_le_sq _ he
  apply le_of_tendsto ((P.data.slices hm).S.distance (P.data.slices hm).gram_limit x y)
  apply Eventually.of_forall
  intro n
  have hp := P.data.W.positive n
  apply le_trans _ (mean_const hp (ε^2)).le
  apply mean_mono hp
  intro t _
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (h (P.family.chosen.φ n) t) 2

theorem sample_closure (i : ℕ) : P.source hm (P.levels depth) i ⊆ closure (P.samples hm depth i) := by
  rintro _ ⟨x,⟨hx,hb⟩,rfl⟩
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨m,hm'⟩ := uniform (P.selected depth i) (P.selected_bound depth i)
    ⟨x.val,hx⟩ hb (ε/2) (by positivity)
  exact ⟨_,⟨m,rfl⟩,(P.dist_uniform hm x (P.generator depth i m) (half_pos he).le hm').trans_lt
    (half_lt_self he)⟩

theorem sample_dense (i : ℕ) :
    P.data.K hm ∩ (P.closedLayer hm (P.levels depth) i : Set (P.data.slices hm).S.H) ⊆
      closure (P.samples hm depth i) :=
  (P.bounded_dense hm _ i).trans (closure_minimal (P.sample_closure hm depth i) isClosed_closure)

theorem sample_scaled (i : ℕ) :
    (P.closedLayer hm (P.levels depth) i : Set (P.data.slices hm).S.H) ⊆
      closure {z | ∃ (r : ℝ) (y : (P.data.slices hm).S.H), y ∈ P.samples hm depth i ∧ z = r • y} := by
  apply (P.scaled_dense hm _ i).trans
  apply closure_minimal _ isClosed_closure
  rintro _ ⟨r,y,hy,rfl⟩
  have h : r • y ∈ closure ((fun x => r • x) '' P.samples hm depth i) :=
    image_closure_subset_closure_image (continuous_const_smul r) ⟨y,P.sample_closure hm depth i hy,rfl⟩
  refine closure_mono (s := (fun x => r • x) '' P.samples hm depth i) ?_ h
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨r,x,hx,rfl⟩

end
end Liouville.Generated.Basis
