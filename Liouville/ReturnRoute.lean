import Liouville.ReturnBudget
import Liouville.ReturnBottom
namespace Liouville.Residues
open Fit Interval Filter
noncomputable section
attribute [local instance] Family.fi Family.di

structure Route {I : Type} (p : I → ℕ) (X Y k : ℕ) (f c z : Row) (δ ε C : ℝ)
    (m : ℕ) (S : Tiles m) {d : ℕ} (A : ReturnSampler 0) (B : ReturnSampler d)
    (R H : ℕ) where
  U : ℕ → ℝ
  Q : ℕ
  M : ℕ
  T : ℕ
  lower : ∀ i, Q ≤ p i
  upper : ∀ i, p i ≤ M
  positive : 1 ≤ M
  cutoff : 1 ≤ T
  length : T ≤ Q^k
  prime : ∀ i, (p i).Prime
  injective : Function.Injective p
  initial : U 1 ^ m ≤ S.total f
  nonneg : ∀ r, 0 ≤ U r
  linear : ∀ r, 1 ≤ r → r < T →
    Expansion A.D 0 A.c A.e A.L (δ/12) R M p
      (fun i => pair X Y (dilate (p i) c) (dilate (r*p i) f) - pair X Y c (dilate r f))
  cube : ∀ r, 1 ≤ r → r < T →
    Expansion B.D d B.c B.e B.L ((δ/12)^m) H M p
      (fun i => U (r*p i)^m - U r^m)
  endTiles : ∀ s, T ≤ s → s ≤ T*M →
    Terminal (m-1) (pair X Y z (dilate s f)) ε C (U s)

variable {F : Family (Real.log 2)} {X Y k m d R H n : ℕ} {f c z : Row} {δ ε C : ℝ}
  {S : Tiles m} {A : ReturnSampler 0} {B : ReturnSampler d}

def Route.transport (P : Route (F.moduli n) X Y k f c z δ ε C m S A B R H)
    (hm : 2 ≤ m) (he : 0 < ε) (hc : 0 ≤ C)
    (ha : A.Ready F (δ/12) R n) (hb : B.Ready F ((δ/12)^m) H n) :
    Transport (F.moduli n) X Y k f c z δ ε (2*C) m S := by
  refine ⟨P.U,P.Q,P.M,P.T,P.lower,P.upper,P.positive,P.cutoff,P.length,P.initial,
    P.nonneg,m-1,?_,?_,?_⟩
  · intro r hr ht
    exact Classical.choice (ha _ P.positive P.prime P.upper P.injective _ (P.linear r hr ht))
  · intro r hr ht
    rw [Nat.sub_add_cancel (by omega : 1 ≤ m)]
    exact Classical.choice (hb _ P.positive P.prime P.upper P.injective _ (P.cube r hr ht))
  intro s hs ht
  exact (P.endTiles s hs ht).bound (P.nonneg s) he.le hc

end
end Liouville.Residues
