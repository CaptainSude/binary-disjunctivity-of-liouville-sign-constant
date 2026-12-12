import Liouville.CentralTube
namespace Liouville.Collision
open Finset
noncomputable section

theorem Slow.mono {b : ℕ} {w : Fin b → ℝ} {M H M' H' : ℝ}
    (h : Slow w M H) (hm : M ≤ M') (hh : H ≤ H') : Slow w M' H' := by
  obtain ⟨m,hn,hb,hs⟩ := h
  exact ⟨m,hn,fun j => (hb j).trans hm,hs.trans hh⟩

theorem uniform_speed (b n : ℕ) (r : ℝ) {K τ : ℝ} (hk : 0 ≤ K) (hτ : 0 < τ) :
    ∃ M H : ℝ, ∀ (A : Mesh) (v : Fin A.V) (x : ℕ) (w : Fin b → ℝ),
      x ∈ A.S → A.mesh ≤ 1 → τ < A.occupied v x → A.Controlled v x n r 2 →
      Central A v x b n K w → Slow w M H := by
  obtain ⟨ε,N,he,he',ht,hN,hn⟩ := precision b K hτ
  have hp : 0 < N := by omega
  let η := ε/(2*(N:ℝ)^b)
  have hη : 0 < η := by unfold η; positivity
  let H := residual b K / η
  have hH : 0 ≤ H := by unfold H residual; positivity
  let H' := max 1 (2*(b*(((N:ℝ)^b+1)*uniformCost r 2 K n)+
      (N:ℝ)^b*(2*uniformCost r 2 (centerCost b K) n)))
  refine ⟨max K ((N:ℝ)^b+1),max H H',?_⟩
  intro A v x w hx hf ho hc D
  rcases form_dichotomy (w := w) D.bounded D.nonzero hH with h|⟨T,u,hT,hv,hj,hu⟩
  · exact h.mono (le_max_left _ _) (le_max_left _ _)
  have hr : residual b K ≤ η*T := ((div_lt_iff₀' hη).mp hT).le
  exact (D.large hx hf hk hN he he' hn (ht.trans ho) hc (hH.trans_lt hT) hr hu hv hj).mono
    (le_max_right _ _) (le_max_right _ _)

theorem Central.oscillation {A : Mesh} {v : Fin A.V} {x b n : ℕ}
    {K r R H M : ℝ} {w : Fin b → ℝ} {m : Fin b → ℤ}
    (D : Central A v x b n K w) (hx : x ∈ A.S) (hk : 0 ≤ K)
    (hc : A.Controlled v x n r R) (hm : ∀ j, |(m j:ℝ)| ≤ M) (hu : |liftZ m ⬝ᵥ w| ≤ H)
    {s t : ℝ} (hs : |s| ≤ R) (ht : |t| ≤ R) :
    |liftZ m ⬝ᵥ D.a s - liftZ m ⬝ᵥ D.a t| ≤ (b*(M*uniformCost r R K n)+H)*|s-t| := by
  have hh := pair_bound (u := liftZ m) hm (D.linear hx hk hc hs ht)
  rw [dotProduct_sub,dotProduct_sub,dotProduct_smul,smul_eq_mul] at hh
  have ha := abs_sub_abs_le_abs_sub (liftZ m ⬝ᵥ D.a s - liftZ m ⬝ᵥ D.a t)
    ((s-t)*(liftZ m ⬝ᵥ w))
  rw [abs_mul] at ha
  linarith only [hh,ha,mul_le_mul_of_nonneg_left hu (abs_nonneg (s-t))]

end
end Liouville.Collision
