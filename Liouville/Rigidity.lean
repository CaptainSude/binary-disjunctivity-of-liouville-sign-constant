import Liouville.Fixed

/-! The arithmetic step of subgrid sampling. All errors are real distances
to integer coefficients, before passage to any asymptotic limit. -/
namespace Liouville.Subgrid
open Finset
noncomputable section

def Near (x ε : ℝ) := ∃ a : ℤ, |x - a| ≤ ε

theorem integer_gap (a : ℤ) (h : |(a:ℝ)| < 1) : a = 0 := by
  by_contra hn
  have he := Int.one_le_abs hn
  have hl : (1:ℝ) ≤ |(a:ℝ)| := by exact_mod_cast he
  exact h.not_ge hl

/-- Two different coprime grids pin the same coefficient to an integer.
The loss is exactly the original error after undoing the dilation. -/
theorem two_grids {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q)
    {x ε : ℝ} (gap : 2*p*q*ε < 1)
    (a : Near (p*x) (p*ε)) (b : Near (q*x) (q*ε)) : Near x ε := by
  obtain ⟨u,hu⟩ := a
  obtain ⟨v,hv⟩ := b
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  have eq : (q:ℤ)*u - p*v = 0 := by
    apply integer_gap
    push_cast
    rw [show (q:ℝ)*u - p*v = p*(q*x-v) - q*(p*x-u) by ring]
    refine (abs_sub _ _).trans_lt ?_
    rw [abs_mul,abs_mul,abs_of_pos hp',abs_of_pos hq']
    linarith [mul_le_mul_of_nonneg_left hu hq'.le,mul_le_mul_of_nonneg_left hv hp'.le]
  obtain ⟨r,s,hrs⟩ := hc.isCoprime
  have he : (p:ℤ)*(r*u+s*v) = u := by
    linear_combination u * hrs - s * eq
  refine ⟨r*u+s*v,?_⟩
  apply le_of_mul_le_mul_left _ hp'
  rw [← abs_of_pos hp',← abs_mul,abs_of_pos hp',mul_sub]
  have ht : (p:ℝ)*↑(r*u+s*v) = u := by exact_mod_cast he
  rwa [ht]

theorem Near.mono {x ε η : ℝ} (h : Near x ε) (he : ε ≤ η) : Near x η := by
  obtain ⟨a,ha⟩ := h
  exact ⟨a,ha.trans he⟩

theorem Near.scale {x ε : ℝ} (h : Near x ε) (m : ℤ) :
    Near (m*x) (|(m:ℝ)| * ε) := by
  obtain ⟨a,ha⟩ := h
  refine ⟨m*a,?_⟩
  rw [Int.cast_mul,← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)

theorem Near.sub {x y ε η : ℝ} (h : Near x ε) (g : Near y η) : Near (x-y) (ε+η) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := g
  refine ⟨a-b,?_⟩
  rw [Int.cast_sub,show x-y-((a:ℝ)-b) = x-a-(y-b) by ring]
  exact (abs_sub _ _).trans (add_le_add ha hb)

theorem near_sum {I : Type} (s : Finset I) (x ε : I → ℝ)
    (h : ∀ i ∈ s, Near (x i) (ε i)) : Near (∑ i ∈ s, x i) (∑ i ∈ s, ε i) := by
  classical
  choose a ha using h
  let b (i : I) : ℤ := if hi : i ∈ s then a i hi else 0
  refine ⟨∑ i ∈ s, b i,?_⟩
  rw [Int.cast_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro i hi
  simpa [b,hi] using ha i hi

variable {I : Type}

/-- A row of the affine coefficient transformation. For multi-indices α, β,
the entries above the diagonal are binomial(β,α) times b^(β-α). -/
structure Row (degree : I → ℕ) (i : I) where
  support : Finset I
  higher : ∀ j ∈ support, degree i < degree j
  entry : I → ℤ

namespace Row
variable {d : I → ℕ} {i : I} (A : Row d i)
def value (x : I → ℝ) := x i + ∑ j ∈ A.support, (A.entry j:ℝ)*x j

def cost (ε : I → ℝ) := ∑ j ∈ A.support, |(A.entry j:ℝ)| * ε j

theorem isolate (q : ℕ) (x ε : I → ℝ) (η : ℝ)
    (approx : Near ((q:ℝ)^d i * A.value x) ((q:ℝ)^d i * η))
    (budget : η + A.cost ε ≤ ε i)
    (ih : ∀ j ∈ A.support, Near (x j) (ε j)) :
    Near ((q:ℝ)^d i * x i) ((q:ℝ)^d i * ε i) := by
  have hs := near_sum A.support (fun j => (A.entry j:ℝ)*x j)
    (fun j => |(A.entry j:ℝ)| * ε j) (fun j hj => (ih j hj).scale _)
  have hm := hs.scale ((q:ℤ)^d i)
  push_cast at hm
  rw [abs_of_nonneg (by positivity : 0 ≤ (q:ℝ)^d i)] at hm
  have h := approx.sub hm
  unfold value at h
  rw [mul_add,add_sub_cancel_right,← mul_add] at h
  exact h.mono (mul_le_mul_of_nonneg_left budget (by positivity))
end Row

def Smooth (d : I → ℕ) (q : ℕ) (A : ∀ i, Row d i) (x ε : I → ℝ) :=
  ∀ i, ∃ η : ℝ, Near ((q:ℝ)^d i * (A i).value x) ((q:ℝ)^d i * η) ∧
    η + (A i).cost ε ≤ ε i

theorem descend {d : I → ℕ} (D : ℕ) (bound : ∀ i, d i ≤ D)
    {p q : ℕ} (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q)
    {A B : ∀ i, Row d i} {x ε : I → ℝ}
    (gap : ∀ i, 2*(p:ℝ)^d i*(q:ℝ)^d i*ε i < 1)
    (ha : Smooth d p A x ε) (hb : Smooth d q B x ε) :
    ∀ i, Near (x i) (ε i) := by
  intro i
  induction i using WellFounded.induction
    (measure (fun i => D-d i)).wf with
  | h i ih =>
    have higher (j : I) (hj : d i < d j) : Near (x j) (ε j) := by
      apply ih
      change D-d j < D-d i
      have := bound j
      omega
    obtain ⟨a,ha',hcost⟩ := ha i
    obtain ⟨b,hb',hcost'⟩ := hb i
    apply two_grids (pow_pos hp (d i)) (pow_pos hq (d i)) (hc.pow _ _)
    · simpa using gap i
    · simpa using (A i).isolate p x ε a ha' hcost
        (fun j hj => higher j ((A i).higher j hj))
    · simpa using (B i).isolate q x ε b hb' hcost'
        (fun j hj => higher j ((B i).higher j hj))
end
end Liouville.Subgrid
