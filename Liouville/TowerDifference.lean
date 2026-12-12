import Liouville.LatticeScale
namespace Liouville.Tower
open Finset LocalSieve
noncomputable section
variable {G : Type} [Group G] {Γ : Subgroup G} {a b M r : ℕ} {g h : ℝ → G}

abbrev Form := MvPolynomial Bool ℚ

def sample (p : Form) (n k : ℤ) := atInt p (fun i => if i then k else n)

theorem slope {σ : Type} (p : MvPolynomial σ ℚ) (s : σ → Bool) :
    ∃ q : MvPolynomial (σ ⊕ σ) ℚ, ∀ (x y : σ → ℤ) (z : ℤ),
    (∀ i, y i - x i = if s i then z else 0) →
      atInt p y - atInt p x = z * atInt q (Sum.elim x y) := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨0,by simp [atInt]⟩
  | add p q hp hq =>
    obtain ⟨u,hu⟩ := hp
    obtain ⟨v,hv⟩ := hq
    refine ⟨u+v,fun x y z h => ?_⟩
    have ha := hu x y z h
    have hb := hv x y z h
    simp only [atInt,map_add] at *
    linear_combination ha + hb
  | mul_X p i hp =>
    obtain ⟨u,hu⟩ := hp
    refine ⟨u * MvPolynomial.X (.inr i) +
      (if s i then MvPolynomial.rename Sum.inl p else 0),fun x y z h => ?_⟩
    have he := hu x y z h
    have hw := h i
    have ht : (fun j => ((Sum.elim x y j : ℤ):ℚ)) ∘ Sum.inl = fun i => (x i:ℚ) := rfl
    cases hi : s i <;>
      simp only [atInt,map_add,map_mul,MvPolynomial.eval_X,hi,Bool.false_eq_true,ite_false,
        ite_true,Sum.elim_inr,map_zero,MvPolynomial.eval_rename,ht] at he hw ⊢
    · rw [sub_eq_zero.mp hw]
      linear_combination (x i:ℚ) * he
    have hz : (y i:ℚ) - x i = z := by exact_mod_cast hw
    linear_combination (y i:ℚ) * he + MvPolynomial.eval (fun j => (x j:ℚ)) p * hz
end
end Liouville.Tower
