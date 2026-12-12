import Liouville.CoeffField

namespace Liouville.Coeff
open Finset Tower Filter Polynomial
noncomputable section
open scoped Classical

variable {I G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
  {M : Model P Γ} {A : M.Sequence I} {E : ℕ → Finset I} {R : ℕ → ℕ}
  {b j d : ℕ} {δ : ℝ} {a : Field ℝ}

theorem coeff_dilate (f : Polynomial ℝ) (c : ℝ) (j : ℕ) :
    (f.comp (C c * X)).coeff j = c^j * f.coeff j := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [add_comp,coeff_add,hf,hg,coeff_add,mul_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial,mul_comp,C_comp,pow_comp,X_comp,
      mul_pow,← map_pow,← mul_assoc,← map_mul,coeff_C_mul_X_pow,coeff_C_mul_X_pow]
    split
    · subst j
      exact mul_comm _ _
    rw [mul_zero]

theorem atOrd_src (A : M.Sequence I) (a : Field ℝ) (j : ℕ) :
    atOrd (src A a) j =
      fun i e => ((A.D i).q e:ℝ)^j * (a i ((A.D i).src e)).coeff j := by
  funext i e
  exact coeff_dilate _ _ _

theorem atOrd_dst (A : M.Sequence I) (a : Field ℝ) (j : ℕ) :
    atOrd (dst A a) j =
      fun i e => ((A.D i).p e:ℝ)^j * (a i ((A.D i).dst e)).coeff j := by
  funext i e
  exact coeff_dilate _ _ _

theorem atOrd_change (A : M.Sequence I) (a : Field ℝ) (j : ℕ) :
    atOrd (change A a) j = diff A j (atOrd a j) := by
  funext i e
  change ((src A a i e) - (dst A a i e)).coeff j = _
  rw [coeff_sub]
  change atOrd (src A a) j i e - atOrd (dst A a) j i e = _
  rw [atOrd_src,atOrd_dst]
  rfl

theorem Controlled.src (h : Controlled A.Y R (ends A E) a) (he : Many A E δ) :
    Controlled A.Y R E (Coeff.src A a) := by
  intro j
  rw [atOrd_src]
  have hx := (h j).pull (W:=E) (fun i => (A.D i).src)
    (Eventually.of_forall (fun _ _ ht => mem_union_left _ (mem_image_of_mem _ ht)))
  have hq := he.label_power (R:=R) (fun i => (A.D i).q) j
    (fun i _ ht => ((A.sites i).labels _ ht).2)
  simpa only [Nat.zero_add,atOrd] using hq.mul hx

theorem Controlled.dst (h : Controlled A.Y R (ends A E) a) (he : Many A E δ) :
    Controlled A.Y R E (Coeff.dst A a) := by
  intro j
  rw [atOrd_dst]
  have hx := (h j).pull (W:=E) (fun i => (A.D i).dst)
    (Eventually.of_forall (fun _ _ ht => mem_union_right _ (mem_image_of_mem _ ht)))
  have hp := he.label_power (R:=R) (fun i => (A.D i).p) j
    (fun i _ ht => ((A.sites i).labels _ ht).1)
  simpa only [Nat.zero_add,atOrd] using hp.mul hx

theorem Near.nat_power_mul {x : ℝ} (h : Near b 0 x) (q j : ℕ) :
    Near b 0 ((q:ℝ)^j*x) := by
  obtain ⟨n,hn⟩ := near_zero_iff.mp h
  apply near_zero_iff.mpr
  refine ⟨(q:ℤ)^j*n,?_⟩
  push_cast
  rw [← hn,mul_left_comm]

theorem Fixed.src (h : Fixed b (ends A E) a) : Fixed b E (Coeff.src A a) := by
  intro j
  rw [atOrd_src]
  filter_upwards [h j] with i hi e he
  exact (hi _ (mem_union_left _ (mem_image_of_mem (A.D i).src he))).nat_power_mul _ _

theorem Fixed.dst (h : Fixed b (ends A E) a) : Fixed b E (Coeff.dst A a) := by
  intro j
  rw [atOrd_dst]
  filter_upwards [h j] with i hi e he
  exact (hi _ (mem_union_right _ (mem_image_of_mem (A.D i).dst he))).nat_power_mul _ _

theorem degree_dilate {f : Polynomial ℝ} (h : f.natDegree ≤ d) (c : ℝ) :
    (f.comp (C c * X)).natDegree ≤ d :=
  natDegree_comp_le.trans ((Nat.mul_le_mul_left _ (natDegree_C_mul_le c X)).trans
    (by simpa using h))

theorem Level.src (h : Level (ends A E) d a) : Level E d (Coeff.src A a) := by
  filter_upwards [h] with i hi e he
  exact degree_dilate (hi _ (mem_union_left _ (mem_image_of_mem (A.D i).src he))) _

theorem Level.dst (h : Level (ends A E) d a) : Level E d (Coeff.dst A a) := by
  filter_upwards [h] with i hi e he
  exact degree_dilate (hi _ (mem_union_right _ (mem_image_of_mem (A.D i).dst he))) _

end
end Liouville.Coeff
