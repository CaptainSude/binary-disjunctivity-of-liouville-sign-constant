import Liouville.LatticeSieveBridge
namespace Liouville.LocalSieve
open Finset
noncomputable section

variable {σ H : Type} [Group H] {b : ℕ}

def rescale (d : ℕ) (p : MvPolynomial σ ℚ) :=
  MvPolynomial.eval₂ MvPolynomial.C
    (fun i => MvPolynomial.X i * MvPolynomial.C (d:ℚ)⁻¹) p

theorem eval_rescale (d : ℕ) (p : MvPolynomial σ ℚ) (x : σ → ℤ) :
    atInt (rescale d p) x = MvPolynomial.eval (fun i => (x i : ℚ)/d) p := by
  unfold atInt rescale
  rw [MvPolynomial.eval_eval₂]
  have he : (MvPolynomial.eval (fun i => (x i:ℚ))).comp MvPolynomial.C = RingHom.id ℚ := by
    ext z
    simp
  rw [he]
  simp only [map_mul,MvPolynomial.eval_X,MvPolynomial.eval_C,div_eq_mul_inv]
  rfl

structure Coordinates (H : Type) [Group H] (b : ℕ) where
  point : (Fin b → ℚ) → H
  lattice : Subgroup H
  law : Fin b → MvPolynomial (Fin b ⊕ Fin b) ℚ
  integral : ∀ x y, (point x)⁻¹*point y ∈ lattice ↔
    ∀ i, Whole (MvPolynomial.eval (Sum.elim x y) (law i))

def Coordinates.grid (C : Coordinates H b) (d : ℕ) : Grid H b where
  point x := C.point (fun i => (x i:ℚ)/d)
  lattice := C.lattice
  law i := rescale d (C.law i)
  integral := by
    intro x y
    rw [C.integral]
    apply forall_congr'
    intro i
    rw [eval_rescale]
    have he : Sum.elim (fun i => (x i:ℚ)/d) (fun i => (y i:ℚ)/d) = (fun i => ((Sum.elim x y i:ℤ):ℚ)/d) := by
      funext j; cases j <;> rfl
    rw [he]

theorem clear_coeff {d : ℕ} (hd : 0 < d) {p : Polynomial ℚ}
    (h : ∀ i, Whole (p.coeff i * d)) :
    ∃ q : Polynomial ℤ, ∀ n : ℤ, p.eval (n:ℚ) = ((q.eval n : ℤ):ℚ)/d := by
  choose a ha using h
  let q := ∑ i ∈ range (p.natDegree+1), Polynomial.monomial i (a i)
  refine ⟨q,fun n => ?_⟩
  rw [eq_div_iff (by exact_mod_cast hd.ne')]
  conv_lhs => lhs; arg 2; rw [p.as_sum_range_C_mul_X_pow]
  simp only [q,Polynomial.eval_finset_sum,Polynomial.eval_mul,Polynomial.eval_C,
    Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_monomial,Int.cast_sum,Int.cast_mul,
    Int.cast_pow,← ha,sum_mul]
  exact sum_congr rfl fun i _ => by ring

theorem Coordinates.rational (C : Coordinates H b) {d : ℕ} (hd : 0 < d)
    (p : Fin b → Polynomial ℚ) (hp : ∀ i j, Whole ((p i).coeff j * d))
    {x : ℝ → H} (hx : ∀ n : ℤ, x n = C.point (fun i => (p i).eval (n:ℚ))) :
    (C.grid d).Rational x := by
  choose q hq using fun i => clear_coeff hd (hp i)
  refine ⟨q,fun n => ?_⟩
  rw [hx]
  simp only [hq]
  rfl

theorem Coordinates.periodic (C : Coordinates H b) {d : ℕ} (hd : 0 < d)
    (p : Fin b → Polynomial ℚ) (hp : ∀ i j, Whole ((p i).coeff j * d))
    {x : ℝ → H} (hx : ∀ n : ℤ, x n = C.point (fun i => (p i).eval (n:ℚ)))
    (n : ℤ) : (x n)⁻¹*x ((n + (C.grid d).period : ℤ) : ℝ) ∈ C.lattice := by
  obtain ⟨q,hq⟩ := C.rational hd p hp hx
  rw [hq,hq]
  exact (C.grid d).periodic q n
end
end Liouville.LocalSieve
