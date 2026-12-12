import Liouville.ReturnPair
namespace Liouville.Residues
open Filter Topology Fit
noncomputable section
variable {I : Type} [Fintype I]

structure Transport (p : I → ℕ) (X Y k : ℕ) (f c z : Row) (δ ε C : ℝ)
    (m : ℕ) (S : Tiles m) where
  U : ℕ → ℝ
  Q : ℕ
  M : ℕ
  T : ℕ
  lower : ∀ i, Q ≤ p i
  upper : ∀ i, p i ≤ M
  positive : 1 ≤ M
  cutoff : 1 ≤ T
  length : T ≤ Q^k
  initial : U 1 ^ m ≤ S.total f
  nonneg : ∀ r, 0 ≤ U r
  exponent : ℕ
  correlations : ∀ r, 1 ≤ r → r < T →
    Subgrid.Comparison p (fun i => 1/(p i:ℝ))
      (fun i => |pair X Y (dilate (p i) c) (dilate (r*p i) f) - pair X Y c (dilate r f)|)
      (reciprocal p * (δ/12))
  cubes : ∀ r, 1 ≤ r → r < T →
    Subgrid.Comparison p (fun i => 1/(p i:ℝ))
      (fun i => |U (r*p i)^(exponent+1) - U r^(exponent+1)|)
      (reciprocal p * (δ/12)^(exponent+1))
  bottom : ∀ s, T ≤ s → s ≤ T*M → |pair X Y z (dilate s f)| ≤ ε + C*U s

def Transport.grid {p : I → ℕ} {X Y k m : ℕ} {f v c z : Row} {δ ε C start u loss : ℝ}
    {S : Tiles m} (A : Transport p X Y k f c z δ ε C m S)
    (hm : 2 ≤ m) (hu : 0 < u) (hl : 0 ≤ loss)
    (hf : ∀ t, |f t| ≤ 1) (hs : start ≤ |pair X Y v (dilate 1 f)| + loss)
    (h₁ : S.total sign ≤ u^m) (h₂ : S.total (f-sign) ≤ u^m) :
    Grid p X Y k v c z start (4*u) loss δ ε C := by
  refine ⟨f,hf,A.U,A.Q,A.M,A.T,A.lower,A.upper,A.positive,A.cutoff,A.length,hs,?_,
    A.nonneg,A.exponent,A.correlations,A.cubes,A.bottom⟩
  apply le_add_of_le_of_nonneg _ hl
  have ht := A.initial.trans (S.stability f sign)
  have hpow : (2:ℝ) ≤ 2^m := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ m by omega)
  have h : A.U 1 ^ m ≤ (4*u)^m := by
    rw [show (4:ℝ) = 2*2 by norm_num,mul_pow,mul_pow,mul_assoc]
    apply ht.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (add_le_add h₁ h₂).trans
    rw [← two_mul]
    exact mul_le_mul_of_nonneg_right hpow (by positivity)
  by_contra! he
  exact (not_lt_of_ge h) (pow_lt_pow_left₀ he (by positivity) (by omega))

end
end Liouville.Residues
