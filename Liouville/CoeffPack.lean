import Liouville.CoeffField

namespace Liouville.Coeff
open Finset Filter Topology Polynomial
noncomputable section
variable {α : Type} {V : ℕ → Finset α} {Y R : ℕ → ℕ} {b d : ℕ}

/-- Assemble the corrections for strictly positive orders. At order zero
the integer part already leaves a uniformly bounded error. -/
theorem pack (d : ℕ) (a : Field α) (h : Level V d a) (r : ℕ → ℕ → α → ℝ)
    (hb : 0 < b) (hy : Tendsto (fun i => (Y i:ℝ)) atTop atTop)
    (hr : ∀ j : ℕ, 0 < j → j ≤ d → Rational b V (r j) ∧
      Small Y R j V (fun i x => (a i x).coeff j - r j i x)) :
    ∃ f : Field α, Level V d f ∧ Fixed b V f ∧ Controlled Y R V (a-f) := by
  let c (j i : ℕ) (x : α) : ℝ :=
    if j = 0 then (⌊(a i x).coeff 0⌋ : ℤ) else r j i x
  let f : Field α := fun i x => ∑ j ∈ range (d+1), monomial j (c j i x)
  have hf (i x) : (f i x).natDegree ≤ d := by
    apply natDegree_sum_le_of_forall_le
    exact fun j hj => (natDegree_monomial_le _).trans (Nat.le_of_lt_succ (mem_range.mp hj))
  have hc (j : ℕ) (hj : j ≤ d) (i x) : (f i x).coeff j = c j i x := by
    simp only [f,finset_sum_coeff,coeff_monomial,sum_ite_eq',mem_range,
      if_pos (Nat.lt_succ_of_le hj)]
  refine ⟨f,Eventually.of_forall (fun i x _ => hf i x),?_,?_⟩
  · intro j
    by_cases hj : j ≤ d
    · by_cases hz : j = 0
      · subst j
        filter_upwards with i x _
        rw [atOrd,hc 0 (Nat.zero_le d)]
        refine near_zero_iff.mpr ⟨(b:ℤ)*⌊(a i x).coeff 0⌋,?_⟩
        simp [c]
      filter_upwards [(hr j (Nat.pos_of_ne_zero hz) hj).1] with i hi x hx
      rw [atOrd,hc j hj]
      simpa only [c,if_neg hz] using hi x hx
    filter_upwards with i x _
    rw [atOrd,coeff_eq_zero_of_natDegree_lt ((hf i x).trans_lt (lt_of_not_ge hj))]
    exact near_zero_iff.mpr ⟨0,by simp⟩
  intro j
  by_cases hj : j ≤ d
  · by_cases hz : j = 0
    · subst j
      refine ⟨1,?_⟩
      filter_upwards [hy.eventually (eventually_ge_atTop (b:ℝ))] with i hi x _
      rw [atOrd,Pi.sub_apply,Pi.sub_apply,coeff_sub,hc 0 (Nat.zero_le d),pow_one,pow_zero,div_one]
      simp only [c,if_true]
      rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
      have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
      linarith only [Int.lt_floor_add_one ((a i x).coeff 0),hb',hi]
    apply (hr j (Nat.pos_of_ne_zero hz) hj).2.congr
    filter_upwards with i x _
    rw [atOrd,Pi.sub_apply,Pi.sub_apply,coeff_sub,hc j hj]
    simp only [c,if_neg hz]
  apply Small.zero.congr
  filter_upwards [h] with i hi x hx
  rw [atOrd,Pi.sub_apply,Pi.sub_apply,coeff_sub,
    coeff_eq_zero_of_natDegree_lt ((hi x hx).trans_lt (lt_of_not_ge hj)),
    coeff_eq_zero_of_natDegree_lt ((hf i x).trans_lt (lt_of_not_ge hj)),sub_zero]

/-- A controlled polynomial with coefficients in a fixed rational lattice
is eventually constant on every vertex of the finite sets. -/
theorem stable {a : Field α} (hl : Level V d a) (hf : Fixed b V a)
    (hc : Controlled Y R V a) (hb : 0 < b)
    (hy : Tendsto (fun i => (Y i:ℝ)) atTop atTop) (hr : Huge Y R) :
    Level V 0 a := by
  have he : ∀ᶠ i in atTop, ∀ j ∈ Ioc 0 d, ∀ x ∈ V i, (a i x).coeff j = 0 :=
    (eventually_all_finset _).mpr fun j hj =>
      (hc j).zero_of_near hb (mem_Ioc.mp hj).1 hy hr (hf j)
  filter_upwards [hl,he] with i hi hi' x hx
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  by_cases hd : j ≤ d
  · exact hi' j (mem_Ioc.mpr ⟨hj,hd⟩) x hx
  exact coeff_eq_zero_of_natDegree_lt ((hi x hx).trans_lt (lt_of_not_ge hd))

end
end Liouville.Coeff
