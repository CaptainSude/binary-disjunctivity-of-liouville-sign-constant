import Liouville.RelativeError
namespace Liouville.Characters
open Finset Filter Topology Sliding Spectrum
noncomputable section
variable {q d r : ℕ}
open Sieve

def rel (χ : DirichletCharacter ℂ q) (v : ℝ) (Q : Finset ℕ) (X H : ℕ) (u : ℝ) (x : ℕ) :=
  ‖bilinear χ v Q (width X H x u) x‖

def RelativeMean :=
  ∀ (A : Scales) (q D : ℕ), 0 < q → ∀ (χ : DirichletCharacter ℂ q) (a ε u : ℝ),
    0 < a → a < 1/4 → 0 < ε → u ∈ Set.Icc (0:ℝ) 1 →
    ∀ᶠ i in atTop, ∀ Q ∈ menu (whole (A.H i) a (1/4)), ∀ v : ℝ, |v| ≤ (A.X i:ℝ)^D →
      ∑ x ∈ Ico (A.X i) (2*A.X i), rel χ v Q (A.X i) (A.H i) u x ≤ ε*A.X i*A.H i*mass Q

theorem integrate_grid {X H k : ℕ} {Q : Finset ℕ} (χ : DirichletCharacter ℂ q) (v : ℝ)
    {ε : ℝ} (he : 0 < ε) (hk : 0 < k) (hc : 8/ε ≤ k) (hh : k ≤ H)
    (hp : ∀ p ∈ Q, p.Prime ∧ (p:ℝ) ≤ (H:ℝ)/k)
    (hu : ∀ j ∈ range (k+1), ∑ x ∈ Ico X (2*X), rel χ v Q X H (j/(k:ℝ)) x ≤
      ε/2/((k:ℝ)+1)*X*H*mass Q) :
    ∑ x ∈ Ico X (2*X), ‖bilinear χ v Q H x‖ ≤ ε*X*H*mass Q := by
  have ht (x) (hx : x ∈ Ico X (2*X)) : ‖bilinear χ v Q H x‖ ≤
      (∑ j ∈ range (k+1), rel χ v Q X H (j/(k:ℝ)) x) + 4*((H:ℝ)/k)*mass Q := by
    obtain ⟨j,hj,hl,hw⟩ := grid hx hk hh
    apply (close χ v x hk hl hw hp).trans
    exact add_le_add (single_le_sum (f := fun j : ℕ => rel χ v Q X H (j/(k:ℝ)) x)
      (fun _ _ => norm_nonneg _) hj) le_rfl
  apply (sum_le_sum ht).trans
  rw [sum_add_distrib,sum_comm,sum_const,nsmul_eq_mul,Nat.card_Ico,show 2*X-X=X by omega]
  apply (add_le_add (sum_le_sum hu) le_rfl).trans
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  have hn := mass_nonneg Q
  have hd : 0 < (k:ℝ) := by exact_mod_cast hk
  have hb : 4*((H:ℝ)/k) ≤ ε/2*H := by
    rw [← mul_div_assoc,div_le_iff₀ hd]
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ he).mp hc) (Nat.cast_nonneg (α := ℝ) H)]
  have hz : ((k:ℝ)+1)*(ε/2/((k:ℝ)+1)*X*H*mass Q) = ε/2*X*H*mass Q := by field_simp
  rw [hz]
  linarith only [mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (X:ℝ)*mass Q)]

end
end Liouville.Characters
