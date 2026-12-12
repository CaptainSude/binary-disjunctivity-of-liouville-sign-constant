import Liouville.TowerGraph
namespace Liouville.Tower.Closure
open Finset
noncomputable section
variable {G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
variable {N d M a b p q r s : ℕ} {ρ B t L : ℝ} {coord : G → Fin d → ℝ}
variable {X Y Z E F R S : ℝ → G}

/-- A sufficient number of consecutive grid tests for polynomial coincidence. -/
def tests (N : ℕ) (t h : ℝ) :=
  (range (N+1)).image fun n : ℕ => h * ((⌈t/h⌉ : ℤ) + (n:ℝ))

theorem tests_count (N : ℕ) (t : ℝ) {h : ℝ} (hh : 0 < h) :
    (tests N t h).card = N+1 := by
  have hi : Function.Injective (fun n : ℕ => h * ((⌈t/h⌉ : ℤ) + (n:ℝ))) := by
    intro m n he
    exact Nat.cast_injective (R:=ℝ) (add_left_cancel (mul_left_cancel₀ hh.ne' he))
  rw [tests,card_image_of_injective _ hi,card_range]

theorem tests_mem {h x : ℝ} (hh : 0 < h) (hx : x ∈ tests N t h) :
    (∃ n : ℤ, x = h*n) ∧ |x-t| ≤ h*(N+1) := by
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
  refine ⟨⟨⌈t/h⌉+n,by push_cast; rfl⟩,?_⟩
  have hn' : (n:ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hn)
  have hl := (div_le_iff₀ hh).mp (Int.le_ceil (t/h))
  have hu := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one (t/h)) hh
  rw [add_mul,div_mul_cancel₀ _ hh.ne'] at hu
  rw [abs_of_nonneg]
  · linarith only [hu,mul_le_mul_of_nonneg_left hn' hh.le]
  linarith only [hl,mul_nonneg hh.le (Nat.cast_nonneg (α:=ℝ) n)]

theorem agree {u v : Polynomial ℝ} {T : Finset ℝ} (hc : N < T.card)
    (hu : u.natDegree ≤ N) (hv : v.natDegree ≤ N)
    (he : ∀ x ∈ T, u.eval x = v.eval x) : u = v := by
  by_contra h
  have hs : T ⊆ (u-v).roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset,Polynomial.mem_roots (sub_ne_zero.mpr h),Polynomial.IsRoot,
      Polynomial.eval_sub,he x hx,sub_self]
  have hh := (card_le_card hs).trans ((Multiset.toFinset_card_le _).trans
    (Polynomial.card_roots' (u-v)))
  exact hc.not_ge (hh.trans ((Polynomial.natDegree_sub_le _ _).trans (max_le hu hv)))

def Poly (coord : G → Fin d → ℝ) (N : ℕ) (E : ℝ → G) :=
  ∀ i, ∃ u : Polynomial ℝ, u.natDegree ≤ N ∧ ∀ t, coord (E t) i = u.eval t

omit [Group G] in
theorem Poly.equal (hi : Function.Injective coord) (he : Poly coord N E)
    (hf : Poly coord N F) {h : ℝ} (hh : 0 < h)
    (ha : ∀ x ∈ tests N t h, E x = F x) : E = F := by
  funext x
  apply hi
  funext i
  obtain ⟨u,hu,hu'⟩ := he i
  obtain ⟨v,hv,hv'⟩ := hf i
  have hx : u = v := by
    apply agree (by rw [tests_count N t hh]; omega : N < (tests N t h).card) hu hv
    intro y hy
    rw [← hu',← hv',ha y hy]
  rw [hu',hv',hx]
end
end Liouville.Tower.Closure
