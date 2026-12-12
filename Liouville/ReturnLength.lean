import Liouville.ReturnStop
namespace Liouville.Interval
open Filter Fit Residues
noncomputable section
variable {a b : ℝ} {d i x r J R : ℕ}

theorem return_long (ha : 0 < a) (hr : ReindexRoom a b d) (J R : ℕ) :
    ∀ᶠ x : ℕ in atTop, R * strideCap a x ^ 2 * J ≤ width a b 5 x := by
  filter_upwards [reindexed_growth ha hr 4 1 (R*J) one_pos] with x hx
  have h := hx ∅ (fun _ => none)
  rw [Nat.div_one] at h
  rw [mul_right_comm]
  exact h.trans (Nat.div_le_self _ _)

structure ReturnPieces (D : Catalog) (d c e : ℕ) (L τ : ℝ) (W r J : ℕ)
    {I : Type} (p : I → ℕ) (E : I → ℝ) where
  count : ℕ
  size : Fin count → ℕ
  cover : ∀ j, W ≤ size j * r * J
  rows : Fin count → Vertex d → Row
  segment : ∀ j A, segments (D.O c) 1 (rows j A) ∨ segments (D.O e) 1 (rows j A)
  weight : Fin count → ℝ
  total : ∑ j, |weight j| * (size j:ℝ)^(d+1) ≤ L
  residue : ∀ _ : Fin count, ∀ l, BlockPoint (d+1) (p l)
  remainder : ∀ l, |E l - ∑ j, weight j * boxError (residue j l)
    (segmentProduct (N := size j) (rows j))| ≤ τ/4

def ReturnPieces.expand {D : Catalog} {c e : ℕ} {L τ : ℝ} {I : Type} {p : I → ℕ} {E : I → ℝ}
    (A : ReturnPieces D d c e L τ (returnWidth a b i x) r J p E)
    (h : R * strideCap a x ^ 2 * J ≤ width a b 5 x)
    (hr : 1 ≤ r) (ht : r < stopAt a i x) (hj : 0 < J) :
    Expansion D d c e L τ R (strideCap a x) p E := by
  refine ⟨A.count,A.size,?_,A.rows,A.segment,A.weight,A.total,A.residue,A.remainder⟩
  intro j
  apply Nat.le_of_mul_le_mul_right _ hj
  apply Nat.le_of_mul_le_mul_left _ hr
  apply (Nat.mul_le_mul ht.le h).trans
  rw [← stop_width]
  exact (A.cover j).trans_eq (by ring)


theorem base_long (ha : 0 < a) (hr : ReindexRoom a b d) (J R : ℕ) :
    ∀ᶠ x : ℕ in atTop, R * strideCap a x ^ 2 * J ≤ positiveLen b x := by
  filter_upwards [(Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (eventually_ge_atTop 1),(radius_grows ha).eventually (eventually_ge_atTop ((R:ℝ)*J))] with x hx h
  change 1 ≤ Real.log x at hx
  have h1 : 1 ≤ radius a x := Real.one_le_rpow hx ha.le
  have hcap : (strideCap a x:ℝ) ≤ radius a x ^ 8 := by
    rw [strideCap,Nat.cast_max,Nat.cast_one]
    exact max_le (one_le_pow₀ h1) (Nat.floor_le (by positivity))
  apply le_trans _ (le_max_right _ _)
  apply Nat.le_floor
  rw [mul_right_comm,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow]
  apply (mul_le_mul h (pow_le_pow_left₀ (Nat.cast_nonneg _) hcap 2) (by positivity)
    (zero_le_one.trans h1)).trans
  rw [← pow_mul,← pow_succ']
  unfold radius
  rw [← Real.rpow_mul_natCast (by linarith : 0 ≤ Real.log x)]
  apply Real.rpow_le_rpow_of_exponent_le hx
  change a*8*((2:ℕ)^d+1 : ℕ) ≤ b-8*a at hr
  have hu : (1:ℝ) ≤ ((2:ℕ)^d:ℝ) := by exact_mod_cast Nat.one_le_pow d 2 (by decide)
  push_cast at hr ⊢
  norm_num at hu ⊢
  nlinarith

def ReturnPieces.baseExpand {D : Catalog} {c e : ℕ} {L τ : ℝ} {I : Type} {p : I → ℕ} {E : I → ℝ}
    (A : ReturnPieces D d c e L τ (positiveLen b x) 1 J p E)
    (h : R * strideCap a x ^ 2 * J ≤ positiveLen b x) (hj : 0 < J) :
    Expansion D d c e L τ R (strideCap a x) p E := by
  refine ⟨A.count,A.size,?_,A.rows,A.segment,A.weight,A.total,A.residue,A.remainder⟩
  intro j
  apply Nat.le_of_mul_le_mul_right _ hj
  simpa using h.trans (A.cover j)

end
end Liouville.Interval
