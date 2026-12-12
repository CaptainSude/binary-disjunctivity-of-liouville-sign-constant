import Liouville.Diagonal
import Liouville.Counts

namespace Liouville.Residues
open Filter Topology Finset
open scoped RealInnerProductSpace
noncomputable section
attribute [local instance] Family.fi Family.di

def jointMean {I : Type} [Fintype I] (p : I → ℕ) (X Y : ℕ) (f : ℕ → ℕ → ℝ) :=
  (∑ i, (1/(p i:ℝ)) * weightedSum X Y (fun k => f k (p i * k))) /
    (reciprocal p * mass X Y)

theorem joint_square {I : Type} [Fintype I] (p : I → ℕ) (X Y : ℕ) (v w : ℕ → ℝ) :
    jointMean p X Y (fun k l => (v k + w l)^2) =
      jointMean p X Y (fun k _ => (v k)^2) +
      jointMean p X Y (fun _ l => (w l)^2) +
      2 * jointMean p X Y (fun k l => v k * w l) := by
  unfold jointMean weightedSum
  rw [← mul_div_assoc,← add_div,← add_div]
  congr 1
  rw [Finset.mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [Finset.mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  ring

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {C : CountModel H E}

/-- All window identities below need only be proved on bounded generators.
No representative for a general point of the completion is assumed. -/
structure Generators (C : CountModel H E) (D : Set H) where
  F : Family (Real.log 2)
  X : ℕ → ℕ
  Y : ℕ → ℕ
  positive : ∀ n, 0 < mass (X n) (Y n)
  coprime : ∀ n i j, i ≠ j → Nat.Coprime (F.moduli n i) (F.moduli n j)
  negligible : Tendsto (fun n => ((1/((X n:ℝ)+1)) * (∏ i, F.moduli n i : ℕ)) /
    mass (X n) (Y n)) atTop (𝓝 0)
  G : Set H
  dense : D ⊆ closure G
  corr : H →ₗ[ℝ] ℝ
  bound : ∀ x, |corr x| ≤ ‖x‖
  v : H → ℕ → ℕ → ℝ
  bounded : ∀ x ∈ G, ∀ n k, |v x n k| ≤ 1
  ordinary : ∀ x ∈ G, Tendsto (fun n => weightedSum (X n) (Y n)
    (fun k => sign k * v x n k) / mass (X n) (Y n)) atTop (𝓝 (corr x))
  slice : ∀ x ∈ G, ∀ j, Tendsto (fun n => weightedSum (X n) (Y n)
    (fun k => sign k * v x n k * indicator (F.moduli n) j k) / mass (X n) (Y n))
    atTop (𝓝 (poisson (Real.log 2) j * C.L j x))
  left : ∀ x ∈ G, Tendsto (fun n => jointMean (F.moduli n) (X n) (Y n)
    (fun k _ => (v x n k)^2)) atTop (𝓝 (‖x‖^2))
  right : ∀ x ∈ G, Tendsto (fun n => jointMean (F.moduli n) (X n) (Y n)
    (fun _ l => (v x n l)^2)) atTop (𝓝 (‖x‖^2))
  mixed : ∀ x ∈ G, ∀ y ∈ G, Tendsto (fun n => jointMean (F.moduli n) (X n) (Y n)
    (fun k l => v x n k * v y n l)) atTop (𝓝 (-⟪C.U x,y⟫))
  distance : ∀ x ∈ G, ∀ y ∈ G, Tendsto (fun n => weightedSum (X n) (Y n)
    (fun k => (v x n k - v y n k)^2) / mass (X n) (Y n)) atTop (𝓝 (‖x-y‖^2))

namespace Generators
variable {D : Set H} (A : Generators C D)

def test : ℕ → H → ℕ → ℝ
  | 0 => fun x n => weightedSum (A.X n) (A.Y n)
      (fun k => sign k * A.v x n k) / mass (A.X n) (A.Y n)
  | 1 => fun x n => jointMean (A.F.moduli n) (A.X n) (A.Y n)
      (fun k l => (A.v x n k + A.v x n l)^2)
  | j+2 => fun x n => weightedSum (A.X n) (A.Y n)
      (fun k => sign k * A.v x n k * indicator (A.F.moduli n) j k) / mass (A.X n) (A.Y n)

def limit : ℕ → H → ℝ
  | 0 => A.corr
  | 1 => fun x => ‖C.R 0 x - C.J 0 x‖^2
  | j+2 => fun x => poisson (Real.log 2) j * C.L j x

theorem rows (i : ℕ) (x : H) (hx : x ∈ A.G) :
    Tendsto (A.test i x) atTop (𝓝 (A.limit i x)) := by
  match i with
  | 0 => exact A.ordinary x hx
  | 1 =>
    have h := ((A.left x hx).add (A.right x hx)).add ((A.mixed x hx x hx).const_mul 2)
    have he : A.limit 1 x = ‖x‖^2 + ‖x‖^2 + 2*(-⟪C.U x,x⟫) := by
      have hs := C.second 0 x
      simp only [Nat.cast_zero,zero_add,mul_one,zero_mul,add_zero] at hs
      simp only [limit,norm_sub_sq_real,C.mixed,C.iso,hs]
      ring
    rw [he]
    exact h.congr' (Eventually.of_forall fun n => (joint_square _ _ _ (A.v x n) (A.v x n)).symm)
  | j+2 => exact A.slice x hx j

theorem cont (i : ℕ) : Continuous (A.limit i) := by
  match i with
  | 0 =>
    exact AddMonoidHomClass.continuous_of_bound A.corr 1
      (fun x => by simpa using A.bound x)
  | 1 =>
    have hr := AddMonoidHomClass.continuous_of_bound (C.R 0) 1
      (fun x => by simpa using C.jensen 0 x)
    have hj := AddMonoidHomClass.continuous_of_bound (C.J 0) 1
      (fun x => by simp [C.iso])
    exact (hr.sub hj).norm.pow 2
  | j+2 =>
    have hl := AddMonoidHomClass.continuous_of_bound (C.L j) 1
      (fun x => by simpa using C.bounded j x)
    exact continuous_const.mul hl

def mismatch (y x : H) (n : ℕ) := jointMean (A.F.moduli n) (A.X n) (A.Y n)
  (fun k l => (A.v x n k + A.v y n l)^2)

def distanceAt (y x : H) (n : ℕ) := weightedSum (A.X n) (A.Y n)
  (fun k => (A.v x n k - A.v y n k)^2) / mass (A.X n) (A.Y n)

theorem mismatch_limit (y : H) (hy : y ∈ A.G) (x : H) (hx : x ∈ A.G) :
    Tendsto (A.mismatch y x) atTop (𝓝 (‖C.R 0 x - C.J 0 y‖^2)) := by
  have h := ((A.left x hx).add (A.right y hy)).add ((A.mixed x hx y hy).const_mul 2)
  have hs := C.second 0 x
  simp only [Nat.cast_zero,zero_add,mul_one,zero_mul,add_zero] at hs
  rw [norm_sub_sq_real,C.mixed,C.iso,hs]
  rw [show ‖x‖^2 - 2*⟪C.U x,y⟫ + ‖y‖^2 =
    ‖x‖^2 + ‖y‖^2 + 2*(-⟪C.U x,y⟫) by ring]
  exact h.congr' (Eventually.of_forall fun n => (joint_square _ _ _ (A.v x n) (A.v y n)).symm)

/-- One diagonal sequence of generators simultaneously realizes all sign
correlations and the vanishing mean-square dilation error. -/
structure Realizes (x : H) where
  seq : ℕ → H
  member : ∀ n, seq n ∈ A.G
  approaches : Tendsto seq atTop (𝓝 x)
  ordinary : Tendsto (fun n => A.test 0 (seq n) n) atTop (𝓝 (A.corr x))
  dilation : Tendsto (fun n => jointMean (A.F.moduli n) (A.X n) (A.Y n)
    (fun k l => (A.v (seq n) n k + A.v (seq n) n l)^2)) atTop (𝓝 0)
  slice : ∀ j, Tendsto (fun n => A.test (j+2) (seq n) n)
    atTop (𝓝 (poisson (Real.log 2) j * C.L j x))

structure Comparisons (x : H) (c : ℕ → H) extends A.Realizes x where
  near : ∀ i, Tendsto (fun n => A.distanceAt (c i) (seq n) n) atTop (𝓝 (‖x-c i‖^2))
  dilated : ∀ i, Tendsto (fun n => A.mismatch (c i) (seq n) n) atTop (𝓝 (‖x-c i‖^2))

theorem realize {x : H} (hx : x ∈ D) (fix : C.U x = x)
    (c : ℕ → H) (hc : ∀ i, c i ∈ A.G) : Nonempty (A.Comparisons x c) := by
  let f := fun i : ℕ => if i%2 = 0 then A.distanceAt (c (i/2)) else A.mismatch (c (i/2))
  let g := fun (i : ℕ) (y : H) => if i%2 = 0 then ‖y-c (i/2)‖^2
    else ‖C.R 0 y - C.J 0 (c (i/2))‖^2
  have hr (i : ℕ) (y : H) (hy : y ∈ A.G) : Tendsto (f i y) atTop (𝓝 (g i y)) := by
    unfold f g
    split
    · exact A.distance y hy _ (hc _)
    · exact A.mismatch_limit _ (hc _) _ hy
  have hcont (i : ℕ) : Continuous (g i) := by
    have hR := AddMonoidHomClass.continuous_of_bound (C.R 0) 1
      (fun y => by simpa using C.jensen 0 y)
    unfold g
    by_cases h : i%2 = 0
    · simp only [if_pos h]
      exact (continuous_id.sub continuous_const).norm.pow 2
    · simp only [if_neg h]
      exact (hR.sub continuous_const).norm.pow 2
  obtain ⟨s,mem,conv,ht,he⟩ := diagonal_two (A.dense hx) A.test f A.limit g
    A.rows hr A.cont hcont
  refine ⟨⟨⟨s,mem,conv,ht 0,?_,fun j => ht (j+2)⟩,?_,?_⟩⟩
  · have h := ht 1
    have hz : A.limit 1 x = 0 := by simp [limit,C.fixed_slice fix]
    rw [hz] at h
    exact h
  · intro i
    simpa [f,g] using he (2*i)
  · intro i
    simpa [f,g,show (2*i+1)%2 = 1 by omega,show (2*i+1)/2 = i by omega,
      C.fixed_slice fix,← map_sub,C.iso] using he (2*i+1)

def Realizes.rep {x : H} (R : A.Realizes x) :
    Representative (A.corr x) (fun j => C.L j x) where
  F := A.F
  X := A.X
  Y := A.Y
  positive := A.positive
  coprime := A.coprime
  negligible := A.negligible
  v n := A.v (R.seq n) n
  bounded n := A.bounded _ (R.member n) n
  ordinary := R.ordinary
  slice := R.slice

end Generators
end
end Liouville.Residues
