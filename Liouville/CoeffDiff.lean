import Liouville.CoeffMixer
import Liouville.CoeffErrors
import Liouville.CoeffRational

namespace Liouville.Coeff
open Finset Tower Filter
noncomputable section
variable {I G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
  {M : Model P Γ} {A : M.Sequence I} {E : ℕ → Finset I} {R : ℕ → ℕ}
  {b B j : ℕ} {δ : ℝ} {a : ℕ → ℝ → ℝ}

def diff (A : M.Sequence I) (j : ℕ) (a : ℕ → ℝ → ℝ) :=
  fun i e => ((A.D i).q e:ℝ)^j*a i ((A.D i).src e) -
    ((A.D i).p e:ℝ)^j*a i ((A.D i).dst e)

theorem diff_sub (A : M.Sequence I) (j : ℕ) (a c : ℕ → ℝ → ℝ) :
    diff A j (fun i x => a i x - c i x) = fun i e => diff A j a i e - diff A j c i e := by
  funext i e
  unfold diff
  ring

theorem Many.label_power (hE : Many A E δ) (p : ℕ → I → ℕ) (j : ℕ)
    (hp : ∀ i, ∀ e ∈ (A.D i).edges, p i e ∈ A.Q i) :
    Small A.Y R 0 E (fun i e => (p i e:ℝ)^j) := by
  refine ⟨j,?_⟩
  filter_upwards [hE.2,A.slow,A.bands.1.eventually (eventually_ge_atTop 2)]
    with i he hs hb e hh
  have hv := ((A.sites i).window.band _ (hp i e (he.1 hh))).2
  have hq : (p i e:ℝ) ≤ A.Y i := by
    have ht := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hb 2
    linarith only [hv,hs,hb,mul_le_mul_of_nonneg_right ht (by linarith : 0 ≤ A.p i)]
  rw [pow_zero,div_one,abs_of_nonneg (by positivity : 0 ≤ (p i e:ℝ)^j)]
  exact pow_le_pow_left₀ (by positivity) hq _

theorem Small.diff (h : Small A.Y R j (ends A E) a) (hE : Many A E δ) :
    Small A.Y R j E (Coeff.diff A j a) := by
  have hs := h.pull (W:=E) (fun i => (A.D i).src)
    (Eventually.of_forall (fun _ _ he => mem_union_left _ (mem_image_of_mem _ he)))
  have ht := h.pull (W:=E) (fun i => (A.D i).dst)
    (Eventually.of_forall (fun _ _ he => mem_union_right _ (mem_image_of_mem _ he)))
  have hp := hE.label_power (R:=R) (fun i => (A.D i).p) j
    (fun i _ he => ((A.sites i).labels _ he).1)
  have hq := hE.label_power (R:=R) (fun i => (A.D i).q) j
    (fun i _ he => ((A.sites i).labels _ he).2)
  simpa only [Nat.zero_add,Coeff.diff] using (hq.mul hs).sub (hp.mul ht) A.grows

theorem Rational.diff (h : Rational b (ends A E) a) (j : ℕ) :
    Rational b E (Coeff.diff A j a) := by
  filter_upwards [h] with i hi e he
  obtain ⟨s,hs⟩ := near_zero_iff.mp
    (hi _ (mem_union_left _ (mem_image_of_mem (A.D i).src he)))
  obtain ⟨t,ht⟩ := near_zero_iff.mp
    (hi _ (mem_union_right _ (mem_image_of_mem (A.D i).dst he)))
  apply near_zero_iff.mpr
  refine ⟨((A.D i).q e:ℤ)^j*s-((A.D i).p e:ℤ)^j*t,?_⟩
  unfold Coeff.diff
  push_cast
  rw [← hs,← ht]
  ring

theorem relation_of_split {g u : ℕ → I → ℝ} (h : Rational b E g)
    (hu : Small A.Y R j E u)
    (he : ∀ᶠ i in atTop, ∀ e ∈ E i, diff A j a i e = g i e + u i e) :
    ∃ B : ℕ, Relation A E R b B j a := by
  obtain ⟨B,hB⟩ := hu
  refine ⟨B,?_⟩
  filter_upwards [h,hB,he] with i hg hu he e hh
  obtain ⟨n,hn⟩ := near_zero_iff.mp (hg e hh)
  refine ⟨n,?_⟩
  change |(b:ℝ)*diff A j a i e - n| ≤ _
  rw [he e hh,mul_add,hn,add_sub_cancel_left,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (hu e hh) (Nat.cast_nonneg _)

end
end Liouville.Coeff
