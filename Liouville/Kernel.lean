import Liouville.PolynomialSplit

namespace Liouville.Subgrid
noncomputable section
variable {G : Type*} [Group G]

/-- A real character and a one-parameter subgroup on which it is the
identity. In the manuscript the latter is t ↦ exp(tV). -/
structure Direction (G : Type*) [Group G] where
  χ : G → ℝ
  add : ∀ x y, χ (x*y) = χ x + χ y
  line : ℝ → G
  mul : ∀ a b, line (a+b) = line a * line b
  section_eq : ∀ t, χ (line t) = t

namespace Direction
variable (D : Direction G)

theorem zero : D.χ 1 = 0 := by
  have h := D.add 1 1
  rw [one_mul] at h
  linarith

theorem neg (g : G) : D.χ g⁻¹ = -D.χ g := by
  have h := D.add g g⁻¹
  rw [mul_inv_cancel,D.zero] at h
  linarith

def kernel : Subgroup G where
  carrier := {g | D.χ g = 0}
  one_mem' := D.zero
  mul_mem' := fun {a b} ha hb => by
    change D.χ (a*b) = 0
    rw [D.add,show D.χ a = 0 from ha,show D.χ b = 0 from hb,add_zero]
  inv_mem' := fun {a} ha => by
    change D.χ a⁻¹ = 0
    rw [D.neg,show D.χ a = 0 from ha,neg_zero]

theorem proper : D.kernel ≠ ⊤ := by
  intro h
  have hn : D.line 1 ∈ D.kernel := by rw [h]; trivial
  change D.χ (D.line 1) = 0 at hn
  rw [D.section_eq] at hn
  exact one_ne_zero hn

theorem line_zero : D.line 0 = 1 := by
  have h := D.mul 0 0
  rw [add_zero] at h
  exact mul_left_cancel (show D.line 0 * D.line 0 = D.line 0 * 1 by rw [← h,mul_one])

theorem line_neg (t : ℝ) : D.line (-t) = (D.line t)⁻¹ := by
  apply mul_left_cancel (a := D.line t)
  rw [← D.mul,add_neg_cancel,D.line_zero,mul_inv_cancel]

theorem multiples (Γ : Subgroup G) (M : ℤ) (h : D.line M ∈ Γ) (r : ℤ) :
    D.line ((M:ℝ)*r) ∈ Γ := by
  induction r using Int.induction_on with
  | zero => simp [D.line_zero]
  | succ n ih =>
    rw [Int.cast_add,Int.cast_one,mul_add,mul_one,D.mul]
    exact Γ.mul_mem ih h
  | pred n ih =>
    rw [Int.cast_sub,Int.cast_one,mul_sub,mul_one,sub_eq_add_neg,D.mul,D.line_neg]
    exact Γ.mul_mem ih (Γ.inv_mem h)

def residual (g : G) (a : ℤ) (b : ℝ) := (D.line b)⁻¹ * g * (D.line a)⁻¹
def conjugate (c h : G) := c⁻¹ * h * c

theorem reduced (g c : G) (a : ℤ) (b : ℝ) (he : D.χ g = a+b) :
    conjugate c (D.residual g a b) ∈ D.kernel := by
  change D.χ _ = 0
  simp only [conjugate,residual,D.add,D.neg,D.section_eq,he]
  ring

/-- Right lattice invariance is used only to remove the final lattice
factor. No right action of the ambient group on the quotient is needed. -/
theorem evaluate (Γ : Subgroup G) (M : ℤ) (hm : D.line M ∈ Γ)
    (F : G → ℝ) (inv : ∀ x γ, γ ∈ Γ → F (x*γ) = F x)
    (g : G) (a : ℤ) (b : ℝ) (j : ℤ) (hj : a % M = j) :
    F g = F (D.line b * D.line j * conjugate (D.line j) (D.residual g a b)) := by
  have he : (a:ℝ) = j + (M:ℝ)*(a/M:ℤ) := by
    exact_mod_cast (show a = j + M*(a/M) by rw [← hj,Int.emod_add_mul_ediv])
  symm
  rw [← inv _ _ (D.multiples Γ M hm (a/M))]
  congr 1
  unfold conjugate residual
  rw [← mul_assoc,← mul_assoc,mul_inv_cancel_right,mul_assoc _ (D.line j),← D.mul]
  rw [← he]
  simp [mul_assoc]
end Direction
end
end Liouville.Subgrid

namespace Liouville.Subgrid.Direction
noncomputable section
variable {G : Type*} [Group G] {k d : ℕ} (D : Direction G)

/-- Freeze the smooth translation at y and the periodic translation on
one residue class. The constant coefficient is absorbed in t. -/
theorem freeze (Γ : Subgroup G) (M : ℤ) (hm : D.line M ∈ Γ)
    (F : G → ℝ) (inv : ∀ x γ, γ ∈ Γ → F (x*γ) = F x)
    {K : ℝ} (hk : 0 ≤ K)
    (lip : ∀ r s w, |F (D.line r * w) - F (D.line s * w)| ≤ K*|r-s|)
    (a : Index k d → ℤ) (v : Index k d → ℝ)
    {B N δ : ℝ} (bound : ∀ i, |v i| ≤ B) (ht : 0 ≤ δ)
    (x y u : Fin k → ℤ) (res : ∀ i, x i ≡ u i [ZMOD M])
    (hx : ∀ i, |(x i:ℝ)/N| ≤ 1) (hy : ∀ i, |(y i:ℝ)/N| ≤ 1)
    (close : ∀ i, |(x i:ℝ)/N - (y i:ℝ)/N| ≤ δ)
    (g : G) (t : ℝ) (he : D.χ g = intPoly a x + (t + poly v (fun i => (x i:ℝ)/N))) :
    let c := D.line (intPoly a u % M : ℤ)
    let b := fun z : Fin k → ℤ => t + poly v (fun i => (z i:ℝ)/N)
    let h := conjugate c (D.residual g (intPoly a x) (b x))
    h ∈ D.kernel ∧
    |F g - F (D.line (b y) * c * h)| ≤ K * (Fintype.card (Index k d) * (B * (δ*(k*d:ℕ)))) := by
  intro c b h
  refine ⟨D.reduced g c _ _ he,?_⟩
  have hh : intPoly a x % M = intPoly a u % M := periodic a res
  have ev : F g = F (D.line (b x) * c * h) := D.evaluate Γ M hm F inv g _ _ _ hh
  rw [ev,mul_assoc,mul_assoc (D.line (b y))]
  apply (lip _ _ _).trans
  apply mul_le_mul_of_nonneg_left _ hk
  unfold b
  rw [add_sub_add_left_eq_sub]
  exact poly_change bound ht hx hy close
end
end Liouville.Subgrid.Direction
