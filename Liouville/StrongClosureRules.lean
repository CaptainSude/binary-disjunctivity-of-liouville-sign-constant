import Liouville.StrongClosureEdges
namespace Liouville.Tower.Closure
open Finset
noncomputable section
variable {G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
variable {N d M a b p q r s : ℕ} {ρ B t L : ℝ} {coord : G → Fin d → ℝ}
variable {X Y Z E F R S : ℝ → G}

variable {W V : ℝ → G} {K : ℕ}

theorem via_displacement {x y z A : ℝ}
    (h₁ : |p*x-q*y| ≤ A) (h₂ : |q*y-r*z| ≤ A) : |p*x-r*z| ≤ 2*A := by
  rw [abs_le] at *
  constructor <;> linarith

theorem around_displacement {x y z w A : ℝ}
    (hq : 0 < q) (h : p+r+s ≤ 6*q) (h₁ : |(p:ℝ)*x-q*y| ≤ A)
    (h₂ : |(p:ℝ)*z-q*w| ≤ A) (h₃ : |(r:ℝ)*x-s*z| ≤ A) :
    |(r:ℝ)*y-s*w| ≤ 6*A := by
  have hp : ((p:ℝ)+r+s) ≤ 6*q := by exact_mod_cast h
  have ha := mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α:=ℝ) r)
  have hb := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) s)
  have hc := mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α:=ℝ) p)
  have hd := mul_le_mul_of_nonneg_right hp ((abs_nonneg _).trans h₁)
  have ht : |(q:ℝ)*(r*y-s*w)| ≤ (q:ℝ)*(6*A) := by
    rw [abs_le]
    obtain ⟨hu,hv⟩ := abs_le.mp (show |(r:ℝ)*(p*x-q*y)| ≤ r*A by simpa [abs_mul] using ha)
    obtain ⟨hw,hz⟩ := abs_le.mp (show |(s:ℝ)*(p*z-q*w)| ≤ s*A by simpa [abs_mul] using hb)
    obtain ⟨hl,hr⟩ := abs_le.mp (show |(p:ℝ)*(r*x-s*z)| ≤ p*A by simpa [abs_mul] using hc)
    constructor <;> linarith only [hu,hv,hw,hz,hl,hr,hd]
  rw [abs_mul,abs_of_pos (by positivity : 0 < (q:ℝ))] at ht
  exact le_of_mul_le_mul_left ht (by positivity)

theorem Threshold.chain {J : Finset ℕ} (hK : Threshold d B ρ K)
    (H : System P Γ) (hinj : Function.Injective coord) (disc : Discrete Γ coord B ρ)
    (hm : 0 < M) (N : ℕ) (t : ℝ) (hL : 0 ≤ L) (Good : (ℝ → G) → Prop)
    (hj : K < J.card) (hp : ∀ a ∈ J, a.Prime)
    (hl : ∀ a ∈ J, ∀ b ∈ J, 1/(M:ℝ)*a*b*(N+1) ≤ L)
    (h : ∀ q ∈ J, ∃ Y E F, Edge P Γ M p q E X Y ∧ Edge P Γ M q r F Y Z ∧
      Regular coord N B ρ t L (via p q r E F) ∧ Good (via p q r E F)) :
    ∃ A, Good A ∧ Edge P Γ M p r A X Z := by
  obtain ⟨q,hq⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hj)
  obtain ⟨_,_,_,h₁,h₂,_⟩ := h q hq
  have he := hK.descend H hinj disc hm N t hL J (scale r X) (scale p Z) Good hj hp hl
    (by
      intro a ha
      obtain ⟨Y,E,F,hx,hy,hg⟩ := h a ha
      obtain ⟨U,hU⟩ := Closure.chain H hx hy
      exact ⟨_,_,hU,hg⟩)
  obtain ⟨A,hA,hR⟩ := he
  exact ⟨A,hA,h₁.1,h₂.2.1,hR⟩

theorem Threshold.rectangle {J : Finset ℕ} (hK : Threshold d B ρ K)
    (H : System P Γ) (hinj : Function.Injective coord) (disc : Discrete Γ coord B ρ)
    (hm : 0 < M) (N : ℕ) (t : ℝ) (hL : 0 ≤ L) (Good : (ℝ → G) → Prop)
    (hj : K < J.card) (hp : ∀ a ∈ J, a.Prime)
    (hl : ∀ a ∈ J, ∀ b ∈ J, 1/(M:ℝ)*a*b*(N+1) ≤ L)
    (h : ∀ p ∈ J, ∃ q X Z E F V, Edge P Γ M p q E X Y ∧ Edge P Γ M p q F Z W ∧
      Edge P Γ M r s V X Z ∧ Regular coord N B ρ t L (around p q r s E F V) ∧
      Good (around p q r s E F V)) :
    ∃ A, Good A ∧ Edge P Γ M r s A Y W := by
  obtain ⟨p,hp'⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hj)
  obtain ⟨_,_,_,_,_,_,_,_,h₃,_⟩ := h p hp'
  have he := hK.descend H hinj disc hm N t hL J (scale s Y) (scale r W) Good hj hp hl
    (by
      intro a ha
      obtain ⟨q,X,Z,E,F,V,hx,hy,hz,hg⟩ := h a ha
      obtain ⟨U,hU⟩ := Closure.rectangle H hx hy hz
      exact ⟨_,_,hU,hg⟩)
  obtain ⟨A,hA,hR⟩ := he
  exact ⟨A,hA,h₃.1,h₃.2.1,hR⟩
end
end Liouville.Tower.Closure
