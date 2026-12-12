import Liouville.StrongClosureDescent
namespace Liouville.Tower.Closure
open Finset
noncomputable section
variable {G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
variable {N d M a b p q r s : ℕ} {ρ B t L : ℝ} {coord : G → Fin d → ℝ}
variable {X Y Z E F R S : ℝ → G}

variable {W U V : ℝ → G}

/-- Undo the common dilation, weakening the grid by its index. -/
theorem rescale (H : System P Γ) (ha : 0 < a) (hr : R ∈ valid P Γ M)
    (he : scale a X = E * scale a Y * R) :
    Witness P Γ M a X Y (scale (a:ℝ)⁻¹ E) (scale (a:ℝ)⁻¹ R) := by
  have hi (f : ℝ → G) : scale (a:ℝ)⁻¹ (scale a f) = f := by
    rw [compose,inv_mul_cancel₀ (by positivity)]
    funext t
    change f (1*t) = f t
    rw [one_mul]
  refine ⟨?_,H.closed _ hr.1 _ (by positivity),?_⟩
  · have h := congrArg (scale (a:ℝ)⁻¹) he
    rwa [hi,map_mul,map_mul,hi] at h
  intro n
  change R ((a:ℝ)⁻¹*(1/M*a*(n:ℝ))) ∈ Γ
  rw [← mul_assoc,← mul_assoc,mul_right_comm (a:ℝ)⁻¹,inv_mul_cancel₀ (by positivity),one_mul]
  exact hr.2 n

def via (p q r : ℕ) (E F : ℝ → G) :=
  scale (q:ℝ)⁻¹ (scale r E * scale p F)

theorem chain (H : System P Γ) (h₁ : Edge P Γ M p q E X Y)
    (h₂ : Edge P Γ M q r F Y Z) :
    ∃ U, Witness P Γ M q (scale r X) (scale p Z) (via p q r E F) U := by
  obtain ⟨hp,hq,R,hR,hx⟩ := h₁
  obtain ⟨_,hr,S,hS,hy⟩ := h₂
  refine ⟨_,rescale H hq ((valid P Γ M).mul_mem (H.scaled hS hp) (H.scaled hR hr)) ?_⟩
  rw [swap _ _ X,hx,map_mul,map_mul,swap _ _ Y,hy,map_mul,map_mul,swap _ _ Z]
  group

def around (p q r s : ℕ) (E F V : ℝ → G) :=
  scale (p:ℝ)⁻¹ ((scale s E)⁻¹ * scale q V * scale r F)

theorem rectangle (H : System P Γ) (h₁ : Edge P Γ M p q E X Y)
    (h₂ : Edge P Γ M p q F Z W) (h₃ : Edge P Γ M r s V X Z) :
    ∃ U, Witness P Γ M p (scale s Y) (scale r W) (around p q r s E F V) U := by
  obtain ⟨hp,hq,R,hR,hx⟩ := h₁
  obtain ⟨_,_,S,hS,hz⟩ := h₂
  obtain ⟨hr,hs,T,hT,ht⟩ := h₃
  refine ⟨_,rescale H hp ((valid P Γ M).mul_mem
    ((valid P Γ M).mul_mem (H.scaled hS hr) (H.scaled hT hq))
    ((valid P Γ M).inv_mem (H.scaled hR hs))) ?_⟩
  have he : scale s (scale q X) = scale q (scale s X) := swap _ _ _
  rw [hx,ht,map_mul,map_mul,map_mul,map_mul,swap _ _ Z,hz,map_mul,map_mul,
    swap _ _ Y,swap _ _ W] at he
  calc
    _ = (scale s E)⁻¹ * (scale s E * scale p (scale s Y) * scale s R) *
          (scale s R)⁻¹ := by group
    _ = _ := by rw [he]; group
end
end Liouville.Tower.Closure
