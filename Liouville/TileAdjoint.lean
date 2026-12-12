import Liouville.TileJet

namespace Liouville.Tile
open Collision
noncomputable section

namespace Adjoint
variable {b m : ℕ} {J : Fin b → Fin b → ℤ} {K B H : ℝ}
  {a d g c : Vec b} {z : ℝ} {l r : Key b} {X Y : Jet b}
  {v w : Key (b+1)}

theorem left_add (J : Fin b → Fin b → ℤ) (a d g : Vec b) :
    bracket J (a+d) g = bracket J a g + bracket J d g := add_dotProduct _ _ _

theorem left_sub (J : Fin b → Fin b → ℤ) (a d g : Vec b) :
    bracket J (a-d) g = bracket J a g - bracket J d g := sub_dotProduct _ _ _

theorem left_neg (J : Fin b → Fin b → ℤ) (a d : Vec b) :
    bracket J (-a) d = -bracket J a d := neg_dotProduct _ _

theorem right_add (hJ : Skew J) (a d g : Vec b) :
    bracket J a (d+g) = bracket J a d + bracket J a g := by
  rw [hJ a (d+g),left_add,hJ d a,hJ g a]
  ring

theorem right_sub (hJ : Skew J) (a d g : Vec b) :
    bracket J a (d-g) = bracket J a d - bracket J a g := by
  rw [hJ a (d-g),left_sub,hJ d a,hJ g a]
  ring

theorem bound (hj : ∀ i j, |(J i j:ℝ)| ≤ K) (ha : ∀ j, |a j| ≤ B)
    (hd : ∀ j, |d j| ≤ H) : |bracket J a d| ≤ b*(B*(b*(K*H))) := by
  have hf (i) : |form J d i| ≤ b*(K*H) := pair_bound (hj i) hd
  exact pair_bound ha hf

/-- With c = g + l - r, all unbounded terms cancel except the single
linear shear by c. -/
theorem identity (hJ : Skew J)
    (h₁ : X.a = a + Y.a + g) (h₂ : X.d = d + Y.d)
    (h₃ : X.z = z + Y.z + (bracket J d Y.a + bracket J a Y.d)/2 + bracket J X.d g/2)
    (l r : Key b) :
    rot J X.a X.d X.z l - rot J Y.a Y.d Y.z r +
      bracket J (g+liftZ l-liftZ r) X.d =
      z - bracket J a d/2 + bracket J d (Y.a+liftZ r) := by
  unfold rot
  rw [h₁,h₃,h₂]
  simp only [left_add,left_sub,right_add hJ]
  rw [hJ Y.a d,hJ (liftZ r) d,hJ g d,hJ g Y.d]
  ring

theorem offset_bound (h₁ : X.a = a + Y.a + g) (ha : ∀ j, |a j| ≤ K)
    (hl : ∀ j, |(X.a + liftZ l) j| ≤ K) (hr : ∀ j, |(Y.a + liftZ r) j| ≤ K) :
    ∀ j, |(g+liftZ l-liftZ r) j| ≤ 3*K := by
  intro j
  have hx := hl j
  rw [h₁] at hx
  have hy := hr j
  simp only [Pi.add_apply,Pi.sub_apply] at hx hy ⊢
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp (ha j),abs_le.mp hx,abs_le.mp hy]

theorem offset_grid (hg : ∀ j, Coeff.Near m 0 (g j)) (l r : Key b) :
    ∀ j, Coeff.Near m 0 ((g+liftZ l-liftZ r) j) := by
  intro j
  obtain ⟨u,hu⟩ := Coeff.near_zero_iff.mp (hg j)
  refine Coeff.near_zero_iff.mpr ⟨u+(m:ℤ)*l j-(m:ℤ)*r j,?_⟩
  simp only [Pi.add_apply,Pi.sub_apply,liftZ,mul_sub,mul_add,hu,
    Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_natCast]

/-- The bounded denominator-m vectors form a finite set. Encode their
scaled coordinates by the offsets from the integer zero. -/
theorem grid (b : ℕ) (hm : 0 < m) (B : ℝ) :
    ∃ D : ℕ, 0 < D ∧ ∃ F : Fin D → Vec b, ∀ c : Vec b,
      (∀ j, |c j| ≤ B) → (∀ j, Coeff.Near m 0 (c j)) → ∃ i, F i = c := by
  let N := ⌈(m:ℝ)*B⌉₊
  let T := Fin b → Fin (2*N+1)
  let e := Fintype.equivFin T
  let val (t : T) : Vec b := fun j => ((t j).val - (N:ℝ))/m
  refine ⟨Fintype.card T,Fintype.card_pos,fun i => val (e.symm i),?_⟩
  intro c hc hg
  have code (j : Fin b) : ∃ t : Fin (2*N+1), (t.val-(N:ℝ))/m = c j := by
    obtain ⟨z,hz⟩ := Coeff.near_zero_iff.mp (hg j)
    have hu : |(z:ℝ)-0| ≤ (N:ℝ) := by
      rw [sub_zero,← hz,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      exact (mul_le_mul_of_nonneg_left (hc j) (Nat.cast_nonneg m)).trans (Nat.le_ceil _)
    obtain ⟨t,ht⟩ := color_offset hu
    rw [Int.floor_zero,zero_add] at ht
    rw [ht,Int.cast_sub,Int.cast_natCast,Int.cast_natCast] at hz
    exact ⟨t,by rw [← hz,mul_div_cancel_left₀ _ (by positivity)]⟩
  choose t ht using code
  refine ⟨e t,?_⟩
  change val (e.symm (e t)) = c
  rw [e.symm_apply_apply]
  exact funext ht

/-- The model leaves the horizontal coordinates unchanged. -/
def shear {D : ℕ} (J : Fin b → Fin b → ℤ) (F : Fin D → Vec b) :
    Models (b+1) D := fun i v =>
  Fin.cons (head v + bracket J (F i) (tail v)) (tail v)

def cost (b : ℕ) (K : ℝ) : ℝ := 3*K + 2*(b*(K*(b*(K*K))))
def extra (b : ℕ) (K : ℝ) : ℝ := b*((3*K)*(b*(K*(2*K))))

theorem forward {C D : ℕ} {F : Fin D → Vec b}
    (hJ : Skew J) (hj : ∀ i j, |(J i j:ℝ)| ≤ K) (hF : ∃ i, F i = c)
    (hc : ∀ j, |c j| ≤ 3*K) (ht : ∀ j, |(d - tail v) j| ≤ 2*K)
    (hs : ∀ j, |tail w j - tail v j| ≤ 3*K)
    (hu : |head w - head v - bracket J c d| ≤ cost b K)
    (hC : max (3*K) (cost b K + extra b K) ≤ (C:ℝ)) :
    matchesKey (shear J F) C v w := by
  obtain ⟨i,hi⟩ := hF
  refine ⟨i,?_⟩
  intro j
  cases j using Fin.cases with
  | zero =>
    rw [shear,Fin.cons_zero,hi]
    change |head w - (head v + bracket J c (tail v))| ≤ _
    have he : |bracket J c (d - tail v)| ≤ extra b K := bound hj hc ht
    rw [right_sub hJ] at he
    apply le_trans _ ((le_max_right _ _).trans hC)
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp hu,abs_le.mp he]
  | succ j =>
    rw [shear,Fin.cons_succ]
    exact (hs j).trans ((le_max_left _ _).trans hC)

theorem head_bound (hJ : Skew J) (hj : ∀ i j, |(J i j:ℝ)| ≤ K)
    (ha : ∀ j, |a j| ≤ K) (hd : ∀ j, |d j| ≤ K) (hz : |z| ≤ K)
    (h₁ : X.a = a + Y.a + g) (h₂ : X.d = d + Y.d)
    (h₃ : X.z = z + Y.z + (bracket J d Y.a + bracket J a Y.d)/2 + bracket J X.d g/2)
    (hr : ∀ j, |(Y.a + liftZ r) j| ≤ K)
    (hx : |rot J X.a X.d X.z l - head v| ≤ K)
    (hy : |rot J Y.a Y.d Y.z r - head w| ≤ K) :
    |head w - head v - bracket J (g+liftZ l-liftZ r) X.d| ≤ cost b K := by
  have h := identity hJ h₁ h₂ h₃ l r
  have h₄ := bound hj ha hd
  have h₅ := bound hj hd hr
  unfold cost
  rw [abs_le]
  constructor <;> linarith only [h,abs_le.mp hx,abs_le.mp hy,abs_le.mp hz,
    abs_le.mp h₄,abs_le.mp h₅,abs_nonneg (bracket J a d)]

end Adjoint

/-- Two marked jets related by a bounded left error and a rational
translation are matched in both directions by a fixed finite family.
Only the bounded difference of the chosen representatives is encoded. -/
theorem adjoint {b m : ℕ} {K : ℝ} {J : Fin b → Fin b → ℤ}
    (hJ : Skew J) (hk : 1 ≤ K) (hj : ∀ i j, |(J i j:ℝ)| ≤ K) (hm : 0 < m) :
    ∃ D C : ℕ, 0 < D ∧ ∃ f : Models (b+1) D,
      ∀ (X Y : Jet b) (v w : Key (b+1)), Related J m K X Y →
        Mark J K X v → Mark J K Y w → matchBoth f C v w := by
  obtain ⟨D,hD,F,hF⟩ := Adjoint.grid b hm (3*K)
  let M := max (3*K) (Adjoint.cost b K + Adjoint.extra b K)
  refine ⟨D,⌈M⌉₊,hD,Adjoint.shear J F,?_⟩
  intro X Y v w hxy hX hY
  obtain ⟨a,d,g,z,ha,hd,hg,hz,h₁,h₂,h₃⟩ := hxy
  obtain ⟨l,hl,hv,hx⟩ := hX
  obtain ⟨r,hr,hw,hy⟩ := hY
  let c := g + liftZ l - liftZ r
  have hc : ∀ j, |c j| ≤ 3*K := Adjoint.offset_bound h₁ ha hl hr
  have hc' : ∀ j, Coeff.Near m 0 (c j) := Adjoint.offset_grid hg l r
  have hu : |head w - head v - bracket J c X.d| ≤ Adjoint.cost b K :=
    Adjoint.head_bound hJ hj ha hd hz h₁ h₂ h₃ hr hx hy
  have hv' (j) : |(X.d-tail v) j| ≤ 2*K :=
    (hv j).trans (by linarith only [hk])
  have hw' (j) : |(X.d-tail w) j| ≤ 2*K := by
    rw [h₂,add_sub_assoc,Pi.add_apply,two_mul]
    exact (abs_add_le _ _).trans (add_le_add (hd j) (hw j))
  have hs (j) : |tail w j - tail v j| ≤ 3*K := by
    have h := hv j
    have h' := hw' j
    rw [Pi.sub_apply] at h h'
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp h,abs_le.mp h']
  refine ⟨Adjoint.forward hJ hj (hF c hc hc') hc hv' hs hu (Nat.le_ceil M),?_⟩
  have hn (j) : |(-c) j| ≤ 3*K := by rw [Pi.neg_apply,abs_neg]; exact hc j
  apply Adjoint.forward hJ hj (hF (-c) hn (fun j => (hc' j).neg)) hn hw' _ _ (Nat.le_ceil M)
  · intro j
    rw [abs_sub_comm]
    exact hs j
  rw [Adjoint.left_neg,show head v - head w - -bracket J c X.d =
    -(head w - head v - bracket J c X.d) by ring,abs_neg]
  exact hu

end
end Liouville.Tile
