import Liouville.DriftPhase
namespace Liouville.Collision
open Finset
noncomputable section

def Slow {b : ℕ} (w : Fin b → ℝ) (M H : ℝ) :=
  ∃ m : Fin b → ℤ, m ≠ 0 ∧ (∀ j, |(m j:ℝ)| ≤ M) ∧ |liftZ m ⬝ᵥ w| ≤ H

theorem tube_slow {b N : ℕ} {C : Cells} {S : Finset ℕ} {K L H ε : ℝ}
    {a : ℝ → Fin b → ℝ} {w v : Fin b → ℝ} {l : ℕ → Fin b → ℤ} {B : ℝ → ℝ}
    (hs : S ⊆ C.ids) (hl : ∀ i ∈ S, |C.left i| ≤ 1)
    (hb : ∀ i ∈ S, ∀ t ∈ Set.Icc (C.left i) (C.right i), |t| ≤ 2)
    (hN : 2 ≤ N) (he : 0 < ε) (he' : ε ≤ 1) (hn : b*((1/(N:ℝ))*K) ≤ ε/2)
    (ht : 24*ε < ∑ i ∈ S, C.width i)
    (ha : LinearTrack a w L) (hv : ∀ j, |v j| ≤ 1) (hu : ∃ j, |v j| = 1)
    (hB : ∀ t s : ℝ, |t| ≤ 2 → |s| ≤ 2 → |B t-B s| ≤ H*|t-s|)
    (hc : ∀ i ∈ S, ∀ t ∈ Set.Icc (C.left i) (C.right i),
      (∀ j, |(a t+liftZ (l i)) j| ≤ K) ∧
      |v ⬝ᵥ (a t+liftZ (l i))-B t| ≤ ε/(2*(N:ℝ)^b)) :
    Slow w ((N:ℝ)^b+1) (max 1 (2*(b*(((N:ℝ)^b+1)*L)+(N:ℝ)^b*H))) := by
  obtain ⟨q,m,hq,hq',hm,hM,hd⟩ := direction_character v hv hu hN
  have hq0 : |q| ≤ (N:ℝ)^b := by rw [abs_of_pos (by linarith : 0 < q)]; exact hq'
  have hp : 0 < N := by omega
  refine ⟨m,hm,hM,Drift.slow (z := fun i => -(m ⬝ᵥ l i)) ?_ he.le he' ht⟩
  apply phase_drift (f := fun t => liftZ m ⬝ᵥ a t - q*B t) hs hl hb
    (fun _ _ ht hs => phase_speed ha hM hq0 hB ht hs)
  intro i hi t ht
  obtain ⟨hx,hy⟩ := hc i hi t ht
  apply (phase_near hd hx hy).trans
  have hh : |q| * (ε/(2*(N:ℝ)^b)) ≤ ε/2 := by
    apply (mul_le_mul_of_nonneg_right hq0 (by positivity : 0 ≤ ε/(2*(N:ℝ)^b))).trans
    exact le_of_eq (by field_simp)
  linarith only [hn,hh]

theorem precision (b : ℕ) (K : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ (ε : ℝ) (N : ℕ), 0 < ε ∧ ε ≤ 1 ∧ 24*ε < τ ∧ 2 ≤ N ∧
      b*((1/(N:ℝ))*K) ≤ ε/2 := by
  let ε := min 1 (τ/25)
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (max 2 (2*b*K/ε))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hN
  have hp : 2 < N := by exact_mod_cast h₁
  refine ⟨ε,N,he,min_le_left _ _,?_,hp.le,?_⟩
  · unfold ε
    linarith [min_le_right (1:ℝ) (τ/25)]
  have h := (div_lt_iff₀ he).mp h₂
  field_simp
  linarith

end
end Liouville.Collision
