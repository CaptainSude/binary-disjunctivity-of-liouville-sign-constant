import Liouville.StrongClosureScale
namespace Liouville.Tower.Closure
open Finset
noncomputable section
variable {G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
variable {N d M a b p q r s : ℕ} {ρ B t L : ℝ} {coord : G → Fin d → ℝ}
variable {X Y Z E F R S : ℝ → G}

variable {R' C : ℝ} {K : ℕ} {J : Finset ℕ} {W : ℝ → G}

structure Setting (P : Subgroup (ℝ → G)) (Γ : Subgroup G) (coord : G → Fin d → ℝ)
    (N M : ℕ) (ρ B R' L : ℝ) (K : ℕ) (J : Finset ℕ) : Prop where
  sys : System P Γ
  inj : Function.Injective coord
  disc : Discrete Γ coord B ρ
  positive : 0 < ρ
  nonneg : 0 ≤ B
  modulus : 0 < M
  large : limit N B ρ ≤ R'
  long : R'^10 ≤ L
  number : Threshold d B ρ K
  many : K < J.card
  primes : ∀ a ∈ J, a.Prime
  band : ∀ a ∈ J, (a:ℝ) ≤ 2*R'

def OnWindows (coord : G → Fin d → ℝ) (N : ℕ) (B R' L t u : ℝ) (E : ℝ → G) :=
  Poly coord N E ∧ ∀ y, |y-t| ≤ L/(2*R') ∨ |y-u| ≤ L/(2*R') →
    ∀ i, |coord (E y) i| ≤ B

def Weak (P : Subgroup (ℝ → G)) (Γ : Subgroup G) (coord : G → Fin d → ℝ)
    (N M : ℕ) (B R' L C : ℝ) (x y : ℝ) (p q : ℕ) (X Y : ℝ → G) :=
  |p*x-q*y| ≤ C ∧ ∃ E, OnWindows coord N B R' L (x*L/q) (y*L/p) E ∧ Edge P Γ M p q E X Y

theorem Setting.chain (A : Setting P Γ coord N M ρ B R' L K J) {x z : ℝ}
    (h : ∀ q ∈ J, ∃ (y : ℝ) (Y E F : ℝ → G),
      |p*x-q*y| ≤ C ∧ |q*y-r*z| ≤ C ∧ Edge P Γ M p q E X Y ∧ Edge P Γ M q r F Y Z ∧
      OnWindows coord N B R' L (x*L/r) (z*L/p) (via p q r E F)) :
    Weak P Γ coord N M B R' L (2*C) x z p r X Z := by
  constructor
  · obtain ⟨a,ha⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) A.many)
    obtain ⟨_,_,_,_,h₁,h₂,_⟩ := h a ha
    exact via_displacement h₁ h₂
  apply A.number.chain A.sys A.inj A.disc A.modulus N (x*L/r)
    (by unfold radius; positivity : 0 ≤ radius R' N) _ A.many A.primes
    (fun a ha b hb => grid_length A.modulus (A.band a ha) (A.band b hb) N)
  intro q hq
  obtain ⟨_,Y,E,F,_,_,hx,hy,hw⟩ := h q hq
  exact ⟨Y,E,F,hx,hy,hw.1.at_scale A.positive A.nonneg A.large A.long
    (fun y h => hw.2 y (Or.inl h)),hw⟩

theorem Setting.rectangle (A : Setting P Γ coord N M ρ B R' L K J) {y w : ℝ}
    (h : ∀ p ∈ J, ∃ (q : ℕ) (x z : ℝ) (X Z E F V : ℝ → G), p+r+s ≤ 6*q ∧
      |p*x-q*y| ≤ C ∧ |p*z-q*w| ≤ C ∧ |r*x-s*z| ≤ C ∧
      Edge P Γ M p q E X Y ∧ Edge P Γ M p q F Z W ∧ Edge P Γ M r s V X Z ∧
      OnWindows coord N B R' L (y*L/s) (w*L/r) (around p q r s E F V)) :
    Weak P Γ coord N M B R' L (6*C) y w r s Y W := by
  constructor
  · obtain ⟨a,ha⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) A.many)
    obtain ⟨_,_,_,_,_,_,_,_,hc,h₁,h₂,h₃,h₄,_⟩ := h a ha
    exact around_displacement h₄.2.1 hc h₁ h₂ h₃
  apply A.number.rectangle A.sys A.inj A.disc A.modulus N (y*L/s)
    (by unfold radius; positivity : 0 ≤ radius R' N) _ A.many A.primes
    (fun a ha b hb => grid_length A.modulus (A.band a ha) (A.band b hb) N)
  intro p hp
  obtain ⟨q,_,_,X,Z,E,F,V,_,_,_,_,hx,hy,hz,hw⟩ := h p hp
  exact ⟨q,X,Z,E,F,V,hx,hy,hz,hw.1.at_scale A.positive A.nonneg A.large A.long
    (fun y h => hw.2 y (Or.inl h)),hw⟩
end
end Liouville.Tower.Closure
