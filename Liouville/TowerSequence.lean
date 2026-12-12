import Liouville.TowerBuild
import Liouville.TowerBand
import Liouville.TowerHeight
namespace Liouville.Tower
open Closure
open Finset Replicate ClusterPack
noncomputable section
open scoped Classical
variable {I G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
  {D : Network ℝ I G} {X : State D P Γ} {Pr : Finset ℕ}
  {p L ρ K β τ : ℝ} {J Y k l H N w d u n a B : ℕ}
  {coord : G → Fin w → ℝ}
variable {h z e b T c : ℕ} {ξ ε y : ℝ}
namespace Model
variable {M : Model P Γ} {T c : ℕ} {δ μ : ℝ}
open Filter Topology

/-- The data in the local lifting theorem, before any new prime
is chosen or any edge is removed. -/
structure Sequence (M : Model P Γ) (I : Type) where
  D : ℕ → Network ℝ I G
  Y : ℕ → ℕ
  Q : ℕ → Finset ℕ
  p : ℕ → ℝ
  L : ℕ → ℝ
  ε : ℝ
  δ : ℝ
  ep : 0 ≤ ε
  dp : 0 < δ
  grows : Tendsto (fun i => (Y i:ℝ)) atTop atTop
  bands : Spectrum.Bands (fun i => (Y i:ℝ)) p Q
  slow : ∀ᶠ i in atTop, (p i)^3 ≤ Y i
  long : ∀ᶠ i in atTop, (p i)^10 ≤ L i
  sites : ∀ i, M.Region (D i) (Y i) (Q i) (p i) (L i) ε
  range : ∀ i, ∀ x ∈ (D i).vertices, (Y i:ℝ)/2 ≤ x
  density : ∀ i, δ*Y i*((Q i).card:ℝ)^2 ≤ (D i).edges.card
  regular : ∀ b : ℕ, ∀ᶠ i in atTop, ∀ v ∈ (D i).vertices,
    M.Z.Aperiodic ((D i).path v) M.N b v (L i)

namespace Sequence
variable (A : M.Sequence I)

theorem size : ∀ᶠ i in atTop, ((A.D i).vertices.card:ℝ) ≤ 2*A.Y i := by
  filter_upwards [A.grows.eventually (eventually_ge_atTop 1)] with i hi
  let U := (A.D i).vertices
  have he : U.card ≤ 2*A.Y i := by
    rw [← card_range (2*A.Y i)]
    apply card_le_card_of_injOn (fun x => ⌊x-(A.Y i:ℝ)/2⌋₊)
    · intro x hx
      have := A.range i x hx
      apply mem_range.mpr
      rw [Nat.floor_lt (by linarith)]
      push_cast
      linarith [(A.sites i).window.range x hx |>.2]
    intro x hx y hy h
    have h₁ := Nat.floor_le (sub_nonneg.mpr (A.range i x hx))
    have h₂ := Nat.floor_le (sub_nonneg.mpr (A.range i y hy))
    have h₃ := Nat.lt_floor_add_one (x-(A.Y i:ℝ)/2)
    have h₄ := Nat.lt_floor_add_one (y-(A.Y i:ℝ)/2)
    change ⌊x-(A.Y i:ℝ)/2⌋₊ = ⌊y-(A.Y i:ℝ)/2⌋₊ at h
    rw [h] at h₁ h₃
    exact (A.sites i).window.separated _ hx _ hy (abs_lt.mpr ⟨by linarith,by linarith⟩)
  exact_mod_cast he

theorem abundant (hp : Residues.Cyclic.PrimeAsymptotics) (r : ℕ) (c : ℝ) :
    ∀ᶠ i in atTop, c*(height (A.Y i):ℝ)^r ≤ (A.Q i).card := by
  filter_upwards [height_small A.grows A.bands (show 0 < (1/2:ℝ) by norm_num) r c,
    band_card hp A.bands] with i h h'
  exact h.trans h'

theorem large (C : M.Constants A.ε K τ) : ∀ᶠ i in atTop, C.Large (A.p i) (A.L i) := by
  have ht := (tendsto_pow_atTop (by decide : 6 ≠ 0)).comp A.bands.1
  exact (A.bands.1.eventually (eventually_ge_atTop _)).and
    (A.long.and (ht.eventually (eventually_ge_atTop _)))
end Sequence
end Model
end
end Liouville.Tower
