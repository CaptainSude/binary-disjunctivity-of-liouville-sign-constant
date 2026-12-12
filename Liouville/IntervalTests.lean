import Liouville.FullTiles
namespace Liouville.Interval
open Fit Finset Filter
noncomputable section

structure Catalog where
  O : ℕ → OrbitClass
  zero : ∀ c, 0 ∈ (O c).family
  neg : ∀ c, ∀ f ∈ (O c).family, -f ∈ (O c).family
  combine : ∀ c d η, ∃ e, ∀ h ∈ (O d).family, ∀ g ∈ (O c).family,
    ∀ s, |s| = η → update s h g ∈ (O e).family

def corr {L : ℕ} (f : Fin L → ℝ) (g : Row) := (∑ t, f t*g t.val)/(L:ℝ)

namespace Catalog
variable (D : Catalog) {T x k : ℕ}

def Inverse (k : ℕ) :=
  ∀ R ζ : ℝ, 0 < R → 0 < ζ → ∃ c ρ, 0 < ρ ∧ ∀ᶠ L : ℕ in atTop,
    ∀ f : Fin L → ℝ, (∀ t, |f t| ≤ R) → ζ < gauge k f ^ (2^k) →
    ∃ g ∈ (D.O c).family, ρ ≤ |corr f g|

def menu (c T : ℕ) : Set Row := {f | (D.O c).onTiles T f}

theorem unit (ht : 0 < T) (c : ℕ) (g : Row) (hg : g ∈ D.menu c T) (t : ℕ) : |g t| ≤ 1 := by
  obtain ⟨f,hf,he⟩ := hg (t/T)
  have h := he (t%T) (Nat.mod_lt t ht)
  rw [Nat.mul_comm,Nat.div_add_mod] at h
  rw [h]
  exact (D.O c).bounded _ hf _

theorem close (c : ℕ) (η : ℝ) (N : ℕ) :
    ∃ d, ∀ T h, Reach (D.menu c T) η N h → h ∈ D.menu d T := by
  induction N with
  | zero =>
    refine ⟨c,fun T h hr => ?_⟩
    cases hr
    exact fun _ => ⟨_,D.zero c,fun _ _ => rfl⟩
  | succ N ih =>
    obtain ⟨d,hd⟩ := ih
    obtain ⟨e,he⟩ := D.combine c d η
    refine ⟨e,fun T h hr => ?_⟩
    cases hr with
    | start => exact fun _ => ⟨_,D.zero e,fun _ _ => rfl⟩
    | @step _ h g s h₁ h₂ h₃ =>
      intro q
      obtain ⟨a,ha,hq⟩ := hd T h h₁ q
      obtain ⟨b,hb,hq'⟩ := h₂ q
      exact ⟨_,he a ha b hb s h₃,fun i hi => by rw [update,hq i hi,hq' i hi,update]⟩

def localModel (hx : 2 ≤ x) (ht : 0 < T) (hk : 0 < k) :=
  (blocks hx ht).model hk (fun c j => Piece (D.O c) j)

theorem oriented {L c : ℕ} {f : Fin L → ℝ} {ρ : ℝ}
    (h : ∃ g ∈ (D.O c).family, ρ ≤ |corr f g|) :
    ∃ g ∈ (D.O c).family, ρ ≤ corr f g := by
  obtain ⟨g,hg,he⟩ := h
  rcases le_total 0 (corr f g) with hh|hh
  · exact ⟨g,hg,by rwa [abs_of_nonneg hh] at he⟩
  rw [abs_of_nonpos hh] at he
  exact ⟨-g,D.neg c g hg,by simpa [corr,neg_div] using he⟩

theorem piece_corr (hx : 2 ≤ x) (j : Index x T) (f g : Row) :
    (layout hx T).avg j (fun t => f t * g (t-j.val*T)) =
    corr (restrict T (j.val*T-1) f) g := by
  have hp := j.property.2.1
  unfold Layout.avg
  change (∑ i ∈ tile j, f (i+1) * g (i+1-j.val*T)) / ((tile j).card:ℝ) = _
  rw [tile,Nat.card_Ico,Nat.add_sub_cancel_left,sum_Ico_eq_sum_range,Nat.add_sub_cancel_left,
    ← Fin.sum_univ_eq_sum_range,corr]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [show j.val*T-1+i.val+1-j.val*T=i.val by omega]
  rfl

theorem single (hx : 2 ≤ x) (ht : 0 < T) (hk : 0 < k) {R ζ ρ : ℝ} {c : ℕ}
    (hp : 0 < ρ) (h : ∀ f : Fin T → ℝ, (∀ t, |f t| ≤ R) → ζ < gauge k f ^ (2^k) →
    ∃ g ∈ (D.O c).family, ρ ≤ |corr f g|) :
    (D.localModel hx ht hk).tiles.Inverse c R ζ ρ := by
  intro f hf j
  change Index x T at j
  let v := restrict T (j.val*T-1) f
  have he : ∃ g ∈ (D.O c).family, 0 ≤ corr v g ∧ (ζ < gauge k v ^ (2^k) → ρ ≤ corr v g) := by
    by_cases hh : ζ < gauge k v ^ (2^k)
    · obtain ⟨g,hg,hr⟩ := D.oriented (h v (fun _ => hf _) hh)
      exact ⟨g,hg,hp.le.trans hr,fun _ => hr⟩
    exact ⟨_,D.zero c,by simp [corr],fun a => (hh a).elim⟩
  obtain ⟨g,hg,hn,he⟩ := he
  refine ⟨fun t => g (t-j.val*T),⟨g,hg,fun i _ => by simp⟩,?_,?_⟩
  · exact hn.trans_eq (piece_corr hx j f g).symm
  intro hh
  exact (he hh).trans_eq (piece_corr hx j f g).symm

end Catalog
end
end Liouville.Interval
