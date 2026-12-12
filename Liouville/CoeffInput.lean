import Liouville.CoeffLinear
import Liouville.TowerExpander

namespace Liouville.Coeff
open Finset Tower Filter Topology Residues.Cyclic
noncomputable section
open scoped Classical

/-- Restrict the tuples to the linear congruence with independent labels
on the two vertex sets. -/
def cross (U V : Finset ℝ) (Q : Finset ℕ) (p : ℝ) (e : ℕ) (a b : ℝ → (ZMod e)ˣ) :=
  (tuples U V Q p).filter (fun t =>
    t.2.1.Coprime e ∧ t.2.2.Coprime e ∧
    (t.2.2:ZMod e)*↑(a t.1.1) = (t.2.1:ZMod e)*↑(b t.1.2))

def LinearInput :=
  ∀ (Y : ℕ → ℕ) (p : ℕ → ℝ) (Q : ℕ → Finset ℕ) (B : ℕ),
    Tendsto (fun i => (Y i:ℝ)) atTop atTop →
    Spectrum.Bands (fun i => (Y i:ℝ)) p Q →
    (∀ᶠ i in atTop, (p i)^3 ≤ Y i) →
    ∃ K v : ℝ, 0 < K ∧ 0 < v ∧ ∀ᶠ i in atTop, ∀ S : Finset ℝ,
      (∀ x ∈ S, (Y i:ℝ)/2 ≤ x ∧ x ≤ 2*Y i) →
      (∀ x ∈ S, ∀ y ∈ S, |x-y| < 1 → x = y) →
      ∀ U ⊆ S, ∀ V ⊆ S, ∀ e : ℕ, 0 < e → e ≤ (Y i)^B → ∀ a b : ℝ → (ZMod e)ˣ,
        ((cross U V (Q i) (p i) e a b).card:ℝ) ≤
          K*(U.card*V.card*((Q i).card:ℝ)^2/Y i/(e.totient:ℝ) +
            (p i)^((2:ℝ)-v)*max (U.card:ℝ) V.card)

theorem cross_one (U V : Finset ℝ) (Q : Finset ℕ) (p : ℝ) (a b : ℝ → (ZMod 1)ˣ) :
    cross U V Q p 1 a b = tuples U V Q p := by
  apply filter_true_of_mem
  intro t _
  exact ⟨Nat.coprime_one_right _,Nat.coprime_one_right _,Subsingleton.elim _ _⟩

theorem LinearInput.expansion (h : LinearInput) : Tower.ExpansionInput := by
  intro Y p Q hy hb hs
  obtain ⟨K,v,hK,hv,he⟩ := h Y p Q 0 hy hb hs
  refine ⟨K,v,hK,hv,?_⟩
  filter_upwards [he] with i hi
  intro S hS sep U hu V hv
  have hm := hi S hS sep U hu V hv 1 one_pos (by simp) (fun _ => 1) (fun _ => 1)
  simpa only [cross_one,Nat.totient_one,Nat.cast_one,div_one] using hm

variable {G I : Type} [Group G] {P : Subgroup (ℝ → G)} {Γ : Subgroup G}

theorem LinearInput.mixer (h : LinearInput) {M : Model P Γ} (A : M.Sequence I)
    (pnt : PrimeAsymptotics) (B : ℕ) :
    ∃ K v : ℝ, 0 < K ∧ 0 < v ∧ ∀ᶠ i in atTop,
      Mixing (A.D i).vertices (A.Q i) (A.p i) (A.Y i) ((A.Y i)^B) K (K*(A.p i)^(-v)) := by
  obtain ⟨C,v,hc,hv,he⟩ := h _ _ _ B A.grows A.bands A.slow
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
  intro V hV e he he' a b
  have hg := (A.sites i).window
  apply (hi _ (fun x hx => ⟨A.range i x hx,(hg.range x hx).2⟩)
    hg.separated V hV V hV e he he' a b).trans
  rw [max_self,mul_add]
  apply add_le_add (le_of_eq (by ring))
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg V.card)) hc.le)
  exact le_of_eq (by ring)

end
end Liouville.Coeff
