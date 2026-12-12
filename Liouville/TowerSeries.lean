import Liouville.TowerRescale
import Liouville.SpectrumRanges
namespace Liouville.Tower
open Finset LocalSieve
noncomputable section
variable {G : Type} [Group G] {Γ : Subgroup G} {a b M r : ℕ} {g h : ℝ → G}

variable {V I : Type} {P : Subgroup (ℝ → G)} {ξ τ W K c p : ℝ} {Y : ℕ} {L T : ℕ}
variable {D : Network ℝ I G}
variable {J : ℕ} {β ρ : ℝ}
open scoped Classical
variable {X : State D P Γ} {u : ℕ}
open ClusterPack Replicate
variable {n m : ℕ} {Pr : Finset ℕ}


open Filter

/-- A sequence of input graphs with one fixed path group. The repetition
count may depend on the scale. -/
structure Series (I : Type) (P : Subgroup (ℝ → G)) (Γ : Subgroup G) where
  D : ℕ → Network ℝ I G
  input : ∀ i, Scenario (D i) P Γ
  unique : ∀ i, ∀ e ∈ (D i).edges, ∀ f ∈ (D i).edges,
    (D i).src e = (D i).src f → (D i).dst e = (D i).dst f →
    (D i).p e = (D i).p f → (D i).q e = (D i).q f → e = f
  density : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in atTop, δ ≤ (input i).τ^2/(2*(input i).K)
  grows : Tendsto (fun i => ((input i).Y:ℝ)) atTop atTop
  bands : Spectrum.Bands (fun i => (input i).Y) (fun i => (input i).p)
    (fun i => (input i).Pr)
  length : ∀ s : ℕ, ∀ᶠ i in atTop, (input i).Y^s ≤ (input i).L^(input i).T

namespace Series
variable (A : Series I P Γ)

abbrev Result := ∀ i, (A.input i).Output

theorem lift : Nonempty A.Result :=
  ⟨fun i => Classical.choice (A.input i).lift⟩

def Fine (Z : A.Result) := ∀ s : ℕ, ∀ᶠ i in atTop, (A.input i).Y^s ≤ (Z i).M

theorem fine (Z : A.Result) : A.Fine Z :=
  fun s => (A.length s).mono (fun i hi => hi.trans (Z i).fine)

theorem power {Y L T s : ℕ} (hL : 2 ≤ L)
    (ht : (Nat.log 2 Y + 1)*s ≤ T) : Y^s ≤ L^T := by
  have hb : Y < 2^(Nat.log 2 Y + 1) := Nat.lt_pow_succ_log_self (by decide) Y
  apply (Nat.pow_le_pow_left hb.le _).trans
  rw [← pow_mul]
  exact (Nat.pow_le_pow_left hL _).trans (Nat.pow_le_pow_right (by omega) ht)

theorem band_shrink {Y : ℕ → ℝ} (hy : Tendsto Y atTop atTop)
    (hb : ∀ᶠ i in atTop, Y i ≤ (A.input i).Y) :
    Spectrum.Bands Y (fun i => (A.input i).p) (fun i => (A.input i).Pr) := by
  refine ⟨A.bands.1,?_,A.bands.2.2⟩
  intro s
  filter_upwards [hy.eventually (eventually_ge_atTop 1), hb,A.bands.2.1 s] with i h₁ h₂ h₃
  exact (pow_le_pow_left₀ (Real.log_nonneg h₁) (Real.log_le_log (by linarith) h₂) _).trans h₃
end Series
end
end Liouville.Tower
