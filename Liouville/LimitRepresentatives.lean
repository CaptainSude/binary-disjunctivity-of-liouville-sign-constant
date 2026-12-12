import Liouville.LimitSign
import Liouville.MixedDivision

namespace Liouville.LimitSpace
open Filter Topology Residues
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℝ V] {q : V → V → ℝ}
    (S : LimitSpace V q) {X : ℕ → ℕ} {v : V →ₗ[ℝ] (ℕ → ℕ → ℝ)}

structure Representatives (B : Set V) (seed : V) where
  pick : S.H → V
  fixed : pick (S.inc seed) = seed
  good : ∀ y ∈ S.inc '' B, pick y ∈ B
  right : ∀ y ∈ S.inc '' B, S.inc (pick y) = y

def select (B : Set V) {seed : V} (hs : seed ∈ B) : S.Representatives B seed := by
  classical
  have h (y : S.H) : ∃ x : V, (y = S.inc seed → x = seed) ∧
      (y ∈ S.inc '' B → x ∈ B ∧ S.inc x = y) := by
    by_cases hy : y = S.inc seed
    · exact ⟨seed,fun _ => rfl,fun _ => ⟨hs,hy.symm⟩⟩
    by_cases hm : y ∈ S.inc '' B
    · obtain ⟨x,hx,he⟩ := hm
      exact ⟨x,fun h' => (hy h').elim,fun _ => ⟨hx,he⟩⟩
    exact ⟨seed,fun _ => rfl,fun h' => (hm h').elim⟩
  choose p hp using h
  exact ⟨p,(hp _).1 rfl,fun y hy => ((hp y).2 hy).1,fun y hy => ((hp y).2 hy).2⟩

theorem scaled_dense {B : Set V} (hb : ∀ x : V, ∃ r : ℝ, ∃ y ∈ B, x = r • y) :
    Dense {x | ∃ (r : ℝ) (y : S.H), y ∈ S.inc '' B ∧ x = r • y} := by
  apply S.dense.mono
  rintro _ ⟨x,rfl⟩
  obtain ⟨r,y,hy,rfl⟩ := hb x
  exact ⟨r,S.inc y,⟨y,hy,rfl⟩,map_smul _ _ _⟩

theorem distance (h : ∀ x y, Tendsto (gram X v x y) atTop (𝓝 (q x y))) (x y : V) :
    Tendsto (fun n => meanOn (X n) (fun t => (v x n t - v y n t)^2))
      atTop (𝓝 (‖S.inc x-S.inc y‖^2)) := by
  rw [← map_sub, S.square]
  have he := h (x-y) (x-y)
  unfold gram at he
  simpa only [map_sub,Pi.sub_apply,sq] using he

end
end Liouville.LimitSpace
