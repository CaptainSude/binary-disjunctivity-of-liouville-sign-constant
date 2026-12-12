import Liouville.TowerSequence
import Liouville.TowerExpansion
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
open Filter Topology Residues.Cyclic

/-- Modulus one, fixed tolerance 1/10, separated sets in Pilatte,
Lemma A.1. The half-open band convention is included in the input. -/
def ExpansionInput :=
  ∀ (Y : ℕ → ℕ) (p : ℕ → ℝ) (Q : ℕ → Finset ℕ),
    Tendsto (fun i => (Y i:ℝ)) atTop atTop →
    Spectrum.Bands (fun i => (Y i:ℝ)) p Q →
    (∀ᶠ i in atTop, (p i)^3 ≤ Y i) →
    ∃ K v : ℝ, 0 < K ∧ 0 < v ∧ ∀ᶠ i in atTop, ∀ S : Finset ℝ,
      (∀ x ∈ S, (Y i:ℝ)/2 ≤ x ∧ x ≤ 2*Y i) →
      (∀ x ∈ S, ∀ y ∈ S, |x-y| < 1 → x = y) →
      ∀ U ⊆ S, ∀ V ⊆ S, ((tuples U V (Q i) (p i)).card:ℝ) ≤
        K*(U.card*V.card*((Q i).card:ℝ)^2/Y i +
          (p i)^((2:ℝ)-v)*max (U.card:ℝ) V.card)

namespace Model.Sequence
variable {M : Model P Γ} (A : M.Sequence I)

theorem expansion (pnt : PrimeAsymptotics) (hp : ExpansionInput) :
    ∃ K v : ℝ, 0 < K ∧ 0 < v ∧ ∀ᶠ i in atTop,
      Expansion (A.D i).vertices (A.Y i) (A.Q i) (A.p i) K (K*(A.p i)^(-v)) := by
  obtain ⟨C,v,hc,hv,he⟩ := hp _ _ _ A.grows A.bands A.slow
  refine ⟨C,v/2,hc,by positivity,?_⟩
  filter_upwards [he,band_card_power pnt A.bands (v/4) (by positivity),
    A.bands.1.eventually (eventually_gt_atTop 0)] with i hi hm hp
  have hz : (A.p i)^((2:ℝ)-v) ≤ (A.p i)^(-(v/2))*((A.Q i).card:ℝ)^2 := by
    calc
      _ = (A.p i)^(-(v/2))*((A.p i)^(1-v/4))^2 := by
        rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_add hp]
        push_cast
        congr 1
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.rpow_nonneg hp.le _) hm _) (Real.rpow_nonneg hp.le _)
  intro U hu V hv
  have hg := (A.sites i).window
  apply (hi _ (fun x hx => ⟨A.range i x hx,(hg.range x hx).2⟩)
    hg.separated U hu V hv).trans
  rw [mul_add]
  apply add_le_add (le_of_eq (by ring))
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hz (le_max_of_le_left (Nat.cast_nonneg U.card))) hc.le)
  exact le_of_eq (by ring)
end Model.Sequence
end
end Liouville.Tower
