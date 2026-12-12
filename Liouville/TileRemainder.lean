import Liouville.TileScene

namespace Liouville.Tile
open Finset Filter Tower Polynomial
noncomputable section
variable {I G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
  {M : Model P Γ} {A : M.Sequence I} {C : Coeff.Chart M}

/-- A common multiple of the denominators clears the coefficients
simultaneously. An integer dilation of time preserves integrality. -/
theorem integer_dilation {α : Type} {V : ℕ → Finset α} {r : Coeff.Field α} {N b q : ℕ}
    (hl : Coeff.Level V N r) (hf : Coeff.Fixed b V r) (hq : 0 < q) (hd : b ∣ q) :
    ∀ᶠ i in atTop, ∀ x ∈ V i, ∀ m : ℕ, ∃ F : Polynomial ℤ, ∀ n : ℕ,
      (r i x).eval ((m:ℝ)*n) = ((F.eval (n:ℤ):ℤ):ℝ)/q := by
  have hc : ∀ᶠ i in atTop, ∀ j ∈ range (N+1), ∀ x ∈ V i,
      Coeff.Near b 0 ((r i x).coeff j) :=
    (eventually_all_finset _).mpr fun j _ => hf j
  filter_upwards [hl,hc] with i hl hc x hx m
  have hi (j : ℕ) : ∃ u : ℤ, (q:ℝ)*(r i x).coeff j = u := by
    by_cases hj : j ∈ range (N+1)
    · exact Coeff.near_zero_iff.mp ((hc j hj x hx).multiple hd)
    have hdeg : (r i x).natDegree < j := by
      have := hl x hx
      rw [mem_range] at hj
      omega
    exact ⟨0,by rw [coeff_eq_zero_of_natDegree_lt hdeg,mul_zero,Int.cast_zero]⟩
  choose a ha using hi
  let F := ∑ j ∈ range (N+1), monomial j (a j * (m:ℤ)^j)
  refine ⟨F,?_⟩
  intro n
  rw [eq_div_iff (by positivity),eval_eq_sum_range' (Nat.lt_succ_of_le (hl x hx))]
  simp only [F,eval_finset_sum,eval_monomial,Int.cast_sum,Int.cast_mul,
    Int.cast_pow,Int.cast_natCast,← ha,sum_mul,mul_pow]
  exact sum_congr rfl fun j _ => by ring

/-- Recover the horizontal path modulo the integer lattice. The right
polynomial correction has a single numerator for all integer times,
whereas the original lattice translation can vary with the time. -/
theorem periodic_correction (D : Coeff.Normalized A C) (q : ℕ) (hq : 0 < q) (hd : D.b ∣ q) :
    ∀ᶠ i in atTop, ∀ x ∈ Coeff.ends A D.U i, ∃ F : Fin M.h → Polynomial ℤ,
      ∀ n : ℕ, ∀ j : Fin M.h, ∃ l : ℤ, M.Z.hor ((A.D i).path x n) j =
        ((D.X.x-D.r) j i x).eval ((D.D.m i:ℝ)*n) + (((F j).eval (n:ℤ):ℤ):ℝ)/q + l := by
  have hr := eventually_all.mpr fun j =>
    integer_dilation (D.horizontal.degR j) (D.horizontal.fixedR j) hq hd
  filter_upwards [D.X.hor,Coeff.ends_mono D.sub A,D.D.huge 0,hr] with i hi hs hn hv x hx
  choose F hF using fun j => hv j x hx (D.D.m i)
  refine ⟨F,?_⟩
  intro n j
  have hm : 0 < (D.D.m i:ℝ) := Nat.cast_pos.mpr (by simpa using hn)
  have hη : D.D.η i x n ∈ Γ := by
    have h := level_one one_pos (D.D.integral i x).2 (n:ℤ)
    rwa [one_mul,Int.cast_natCast] at h
  have he : D.D.path i x ((D.D.m i:ℝ)*n) = (A.D i).path x n * D.D.η i x n := by
    rw [D.D.path_eq]
    change ((A.D i).path x * D.D.η i x) (1/(D.D.m i:ℝ)*(D.D.m i*n)) = _
    rw [← mul_assoc,div_mul_cancel₀ _ hm.ne',one_mul,Pi.mul_apply]
  obtain ⟨u,hu⟩ := M.Z.integral_h _ hη j
  refine ⟨-u,?_⟩
  simp only [Pi.sub_apply,eval_sub,hi x (hs hx),he,C.hor,Pi.add_apply,hu,hF j n,Int.cast_neg]
  ring

end
end Liouville.Tile
