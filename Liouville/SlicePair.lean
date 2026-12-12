import Liouville.Independence
namespace Liouville
open Filter Topology Residues
noncomputable section

theorem NetAt.mul {B : ℕ} {f g : ℕ → ℝ} {ε : ℝ}
    (hf : NetAt B f (ε/2)) (hg : NetAt B g (ε/2)) (hb : ∀ t, |g t| ≤ 1) :
    NetAt B (fun t => f t * g t) ε := by
  obtain ⟨N,F,hF,hu,hn⟩ := hf
  obtain ⟨M,G,hG,hv,hm⟩ := hg
  have hp : (N:ℝ) ≠ 0 := by exact_mod_cast (Fin.pos (hu 0).choose).ne'
  have hq : (M:ℝ) ≠ 0 := by exact_mod_cast (Fin.pos (hv 0).choose).ne'
  let Z := Fin N × Fin M
  let e := Fintype.equivFin Z
  refine ⟨Fintype.card Z,fun r i => F (e.symm r).1 i * G (e.symm r).2 i,?_,?_,?_⟩
  · intro r i
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hG _ _)).trans (hF _ _)
  · intro t
    obtain ⟨u,hu'⟩ := hu t
    obtain ⟨v,hv'⟩ := hv t
    refine ⟨e (u,v),?_⟩
    intro i
    simp only [Equiv.symm_apply_apply]
    rw [show F u i * G v i - f (t+i.val) * g (t+i.val) =
        F u i * (G v i - g (t+i.val)) + (F u i - f (t+i.val)) * g (t+i.val) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    linarith [(mul_le_of_le_one_left (abs_nonneg (G v i - g (t+i.val))) (hF u i)).trans (hv' i),
      (mul_le_of_le_one_right (abs_nonneg (F u i - f (t+i.val))) (hb (t+i.val))).trans (hu' i)]
  · simp only [Z,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Real.log_mul hp hq,add_div]
    linarith

namespace Residues
variable {a : ℝ} {X : ℕ → ℕ} {f g : ℕ → ℕ → ℝ}

theorem ShortBlocks.mul (hf : ShortBlocks a X f) (hg : ShortBlocks a X g)
    (hb : ∀ n t, |g n t| ≤ 1) : ShortBlocks a X (fun n t => f n t * g n t) := by
  intro ε he
  filter_upwards [hf (ε/2) (by positivity),hg (ε/2) (by positivity)] with n hu hv
  exact hu.mul hv (hb n)

theorem ShortBlocks.pair (hf : ShortBlocks a X f) (hg : ShortBlocks a X g)
    (hm : MertensInput) (ha : 0 < a) (hu : 8*a < 1) (hx : Tendsto X atTop atTop)
    (hf' : ∀ n t, |f n t| ≤ 1) (hg' : ∀ n t, |g n t| ≤ 1)
    (j : ℕ) {b : ℝ}
    (h : Tendsto (fun n => meanOn (X n) (fun t => f n t * g n t)) atTop (𝓝 b)) :
    Tendsto (fun n => conditional a j (X n) (fun t => f n t * g n t)) atTop (𝓝 b) := by
  apply (hf.mul hg hg').condition hm ha hu hx _ j h
  intro n t
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hg' n t)).trans (hf' n t)

end Residues
end
end Liouville
