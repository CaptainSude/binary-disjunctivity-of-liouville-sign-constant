import Liouville.CoeffMixer
import Liouville.CoeffErrors
import Liouville.CoeffRational

namespace Liouville.Coeff
open Finset Tower Filter
noncomputable section
variable {I G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
  {M : Model P Γ}

/-- A bounded-denominator rational part and a small remainder, on all
vertices incident to at least one retained edge. -/
def Removed (A : M.Sequence I) (E : ℕ → Finset I) (R : ℕ → ℕ)
    (j b : ℕ) (a r : ℕ → ℝ → ℝ) :=
  Rational b (ends A E) r ∧ Small A.Y R j (ends A E) (fun i x => a i x - r i x)

namespace Removed
variable {A : M.Sequence I} {E U : ℕ → Finset I} {R : ℕ → ℕ}
  {j b c : ℕ} {a r : ℕ → ℝ → ℝ}

theorem mono (h : Removed A E R j b a r) (hu : ∀ᶠ i in atTop, U i ⊆ E i) :
    Removed A U R j b a r :=
  ⟨h.1.mono (ends_mono hu A),h.2.mono (ends_mono hu A)⟩

theorem multiple (h : Removed A E R j b a r) (hbc : b ∣ c) :
    Removed A E R j c a r :=
  ⟨h.1.multiple hbc,h.2⟩
end Removed

/-- Iterate a single-coefficient removal on a finite collection, shrinking
the edge sets successively and taking a product of the denominators. -/
theorem batch {T : Type} (S : Finset T) (j : T → ℕ) (a : T → ℕ → ℝ → ℝ)
    {A : M.Sequence I} {E : ℕ → Finset I} {R : ℕ → ℕ} {δ : ℝ} (hE : Many A E δ)
    (step : ∀ t ∈ S, ∀ {U : ℕ → Finset I} {d : ℝ}, Many A U d →
      (∀ᶠ i in atTop, U i ⊆ E i) →
      ∃ V c b r, Many A V c ∧ (∀ᶠ i in atTop, V i ⊆ U i) ∧
        0 < b ∧ Removed A V R (j t) b (a t) r) :
    ∃ V c b, ∃ r : T → ℕ → ℝ → ℝ, Many A V c ∧ (∀ᶠ i in atTop, V i ⊆ E i) ∧
      0 < b ∧ ∀ t ∈ S, Removed A V R (j t) b (a t) (r t) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨E,δ,1,0,hE,Eventually.of_forall (fun _ => Subset.rfl),one_pos,by simp⟩
  | @insert t S ht ih =>
    obtain ⟨U,d,b,r,hU,hsub,hb,hr⟩ := ih (fun u hu => step u (mem_insert_of_mem hu))
    obtain ⟨V,c,b',r',hV,hsub',hb',hr'⟩ := step t (mem_insert_self t S) hU hsub
    refine ⟨V,c,b*b',Function.update r t r',hV,?_,Nat.mul_pos hb hb',?_⟩
    · filter_upwards [hsub,hsub'] with i hi hi'
      exact hi'.trans hi
    intro u hu
    rcases mem_insert.mp hu with rfl | hmem
    · rw [Function.update_self]
      exact hr'.multiple (dvd_mul_left _ _)
    have hn : u ≠ t := fun he => ht (he ▸ hmem)
    rw [Function.update_of_ne hn]
    exact ((hr u hmem).mono hsub').multiple (dvd_mul_right _ _)

end
end Liouville.Coeff
