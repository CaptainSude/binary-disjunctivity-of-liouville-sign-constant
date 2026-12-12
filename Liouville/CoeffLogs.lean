import Liouville.CoeffModel
import Liouville.CoeffIntegralField

namespace Liouville.Coeff
open Finset Tower Filter Polynomial
noncomputable section
variable {G α : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
  {M : Model P Γ} {V : ℕ → Finset α} {f : ℕ → α → ℝ → G}

theorem logs (M : Model P Γ) {f : ℕ → α → ℝ → G}
    (hf : ∀ᶠ i in atTop, ∀ e ∈ V i, f i e ∈ P) :
    Nonempty (Logs M V f) := by
  have h (j : Fin M.w) (i : ℕ) (e : α) :
      ∃ p : ℝ[X], f i e ∈ P →
        p.natDegree ≤ M.N ∧ ∀ t, M.coord (f i e t) j = p.eval t := by
    by_cases he : f i e ∈ P
    · obtain ⟨p,hp⟩ := M.poly _ he j
      exact ⟨p,fun _ => hp⟩
    exact ⟨0,fun he' => False.elim (he he')⟩
  choose g hg using h
  have hd (j : Fin M.w) : Level V M.N (g j) := by
    filter_upwards [hf] with i hi e he
    exact (hg j i e (hi e he)).1
  refine ⟨⟨fun u => g (M.project.hor u),fun v => g (M.project.ver v),
    fun u => hd _,fun v => hd _,?_,?_⟩⟩
  · filter_upwards [hf] with i hi e he t u
    rw [M.project.horizontal]
    exact ((hg _ i e (hi e he)).2 t).symm
  filter_upwards [hf] with i hi e he t v
  rw [M.project.vertical]
  exact ((hg _ i e (hi e he)).2 t).symm

theorem Logs.fixed (D : Logs M V f)
    (hf : ∀ᶠ i in atTop, ∀ e ∈ V i, f i e ∈ valid P Γ 1) :
    (∀ u, Fixed M.N.factorial V (D.x u)) ∧ (∀ v, Fixed M.N.factorial V (D.z v)) := by
  have h : ∀ᶠ i in atTop, ∀ e ∈ V i, ∀ n : ℤ, f i e n ∈ Γ := by
    filter_upwards [hf] with i hi e he n
    have ht := level_one one_pos (hi e he).2 n
    rwa [one_mul] at ht
  constructor
  · intro u
    apply (D.hx u).fixed_of_integral
    filter_upwards [h,D.hor] with i hi hg e he n
    rw [hg e he _ u]
    exact M.Z.integral_h _ (hi _ he n) u
  intro v
  apply (D.hz v).fixed_of_integral
  filter_upwards [h,D.ver] with i hi hg e he n
  rw [hg e he _ v]
  exact M.Z.integral_v _ (hi _ he n) v
end
end Liouville.Coeff
