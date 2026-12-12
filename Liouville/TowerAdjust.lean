import Liouville.TowerScale
namespace Liouville.Tower
open Finset LocalSieve
noncomputable section
variable {G : Type} [Group G] {Γ : Subgroup G} {a b M r : ℕ} {g h : ℝ → G}

variable {P : Subgroup (ℝ → G)} {s p q : ℕ}

theorem System.scaled (H : System P Γ) (hg : g ∈ valid P Γ M) (hs : 0 < s) :
    scale s g ∈ valid P Γ M :=
  ⟨H.closed _ hg.1 s (by positivity),level_scale hg.2 s⟩

theorem System.first (H : System P Γ) (hm : 0 < M) (hr : 0 < r)
    (hs : 0 < s) (hc : s.Coprime r) (hg : g ∈ valid P Γ M) :
    ∃ θ ∈ valid P Γ M, g * scale s θ ∈ level Γ (M*r) := by
  have hi := (valid P Γ M).inv_mem hg
  obtain ⟨x,hx,y,_,h₁,h₂,he⟩ := H.charts.split hi.1
    (by positivity : 0 < 1/(M:ℝ)) hs hr hc hi.2
  refine ⟨scale (s:ℝ)⁻¹ x,⟨H.closed x hx _ (by positivity),?_⟩,?_⟩
  · intro n
    change x ((s:ℝ)⁻¹*(1/M*(n:ℝ))) ∈ Γ
    rw [← mul_assoc,mul_comm (s:ℝ)⁻¹,← div_eq_mul_inv]
    exact h₁ n
  rw [compose,mul_inv_cancel₀ (by positivity),show scale 1 x = x by
    funext t; change x (1*t) = x t; rw [one_mul]]
  have hw : g*x = y⁻¹ := by
    have ht := congrArg (fun z => g*z) he
    simp only [mul_inv_cancel,← mul_assoc] at ht
    exact eq_inv_of_mul_eq_one_left ht.symm
  rw [hw,level,Nat.cast_mul,← div_div]
  exact (lattice Γ _).inv_mem h₂

def Rigid (Γ : Subgroup G) (B U : ℝ → G) :=
  B⁻¹ * U * B ∈ lattice Γ 1 → ∃ z ∈ Γ, z ∈ Subgroup.center G ∧ ∀ t, (B⁻¹ * U * B) t = z

theorem Rigid.transfer {B C E F R S : ℝ → G}
    (hr : Rigid Γ B (E * F⁻¹)) (ha : B = E*C*R) (hb : B = F*C*S)
    (hm : 0 < M) (hu : 0 < r)
    (hR : R ∈ level Γ (M*r)) (hS : S ∈ level Γ M) :
    S ∈ level Γ (M*r) := by
  have he : B⁻¹ * (E * F⁻¹) * B = R⁻¹ * S := by
    nth_rw 1 [ha]
    rw [hb]
    group
  have ht : B⁻¹ * (E * F⁻¹) * B ∈ lattice Γ 1 := by
    rw [he]
    exact (lattice Γ 1).mul_mem ((lattice Γ 1).inv_mem (level_one (by positivity) hR))
      (level_one hm hS)
  obtain ⟨z,hz,_,h⟩ := hr ht
  have hx : R⁻¹*S ∈ level Γ (M*r) := by
    rw [← he]
    intro n
    rw [h]
    exact hz
  simpa using (level Γ (M*r)).mul_mem hR hx
end
end Liouville.Tower
