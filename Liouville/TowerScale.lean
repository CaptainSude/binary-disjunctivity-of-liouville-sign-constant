import Liouville.TowerCRT
namespace Liouville.Tower
open Finset LocalSieve
noncomputable section
variable {G : Type} [Group G] {Γ : Subgroup G} {a b M r : ℕ} {g h : ℝ → G}

variable {P : Subgroup (ℝ → G)} {s p q : ℕ}

def scale (u : ℝ) : (ℝ → G) →* (ℝ → G) where
  toFun f t := f (u*t)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem compose (a b : ℝ) (f : ℝ → G) : scale a (scale b f) = scale (a*b) f := by
  funext t
  exact congrArg f (by ring : b*(a*t) = (a*b)*t)

theorem swap (a b : ℝ) (f : ℝ → G) : scale a (scale b f) = scale b (scale a f) := by
  rw [compose,compose,mul_comm]

structure System (P : Subgroup (ℝ → G)) (Γ : Subgroup G) : Prop where
  charts : Charts P Γ
  closed : ∀ g ∈ P, ∀ x : ℝ, 0 < x → scale x g ∈ P

def level (Γ : Subgroup G) (M : ℕ) := lattice Γ (1/M)
def valid (P : Subgroup (ℝ → G)) (Γ : Subgroup G) (M : ℕ) := P ⊓ level Γ M

theorem level_one (hm : 0 < M) (hg : g ∈ level Γ M) : g ∈ lattice Γ 1 := by
  have h := subgrid Γ (1/M) M hg
  rwa [div_mul_cancel₀ _ (by positivity)] at h

theorem level_scale (hg : g ∈ level Γ M) (s : ℕ) : scale s g ∈ level Γ M := by
  intro n
  change g ((s:ℝ)*(1/M*(n:ℝ))) ∈ Γ
  have h := hg ((s:ℤ)*n)
  push_cast at h
  convert h using 1
  ring_nf

theorem level_up (hg : g ∈ level Γ M) (hr : 0 < r) :
    scale r g ∈ level Γ (M*r) := by
  intro n
  change g ((r:ℝ)*(1/((M*r:ℕ):ℝ)*(n:ℝ))) ∈ Γ
  rw [Nat.cast_mul,← mul_assoc,show (r:ℝ)*(1/((M:ℝ)*r)) = 1/M by
    rw [← div_div,mul_div_cancel₀ _ (by positivity)]]
  exact hg n

theorem level_down (hr : 0 < r) (hg : g ∈ level Γ (M*r)) : g ∈ level Γ M := by
  have h := subgrid Γ (1/((M*r:ℕ):ℝ)) r hg
  rwa [Nat.cast_mul,← div_div,div_mul_cancel₀ _ (by positivity)] at h

theorem System.refine_level (H : System P Γ) (hm : 0 < M) (hr : 0 < r)
    (hs : 0 < s) (hc : s.Coprime r) (hg : g ∈ valid P Γ M)
    (hd : scale s g ∈ level Γ (M*r)) : g ∈ level Γ (M*r) := by
  apply H.charts.intersect hg.1 (by positivity : 0 < 1/((M*r:ℕ):ℝ)) hs hr hc
  · intro n
    rw [mul_assoc,mul_left_comm]
    exact hd n
  rw [Nat.cast_mul,← div_div,div_mul_cancel₀ _ (by positivity)]
  exact hg.2
end
end Liouville.Tower
