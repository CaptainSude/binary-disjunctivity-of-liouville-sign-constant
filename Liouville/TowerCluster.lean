import Liouville.TowerAdjust
namespace Liouville.Tower
open Finset LocalSieve
noncomputable section
variable {G : Type} [Group G] {Γ : Subgroup G} {a b M r : ℕ} {g h : ℝ → G}

variable {P : Subgroup (ℝ → G)} {s p q : ℕ}

theorem Rigid.adjusted {B U θ : ℝ → G} (h : Rigid Γ B U)
    (ht : θ ∈ lattice Γ 1) : Rigid Γ (B*θ) U := by
  intro hh
  have he : B⁻¹*U*B ∈ lattice Γ 1 := by
    convert (lattice Γ 1).mul_mem ((lattice Γ 1).mul_mem ht hh) ((lattice Γ 1).inv_mem ht) using 1
    group
  obtain ⟨z,hz,hc,hu⟩ := h he
  refine ⟨z,hz,hc,fun t => ?_⟩
  rw [show (B*θ)⁻¹*U*(B*θ) = θ⁻¹*(B⁻¹*U*B)*θ by group,Pi.mul_apply,Pi.mul_apply,
    Pi.inv_apply,hu,Subgroup.mem_center_iff.mp hc (θ t)⁻¹]
  group

theorem cluster_transfer (H : System P Γ) (hm : 0 < M) (hr : 0 < r)
    (hs : 0 < s) (hc : s.Coprime r)
    {B Z W E F L R S T : ℝ → G}
    (hx : scale s B = E * scale r Z * R) (hy : scale a B = F * scale r W * S)
    (hz : scale a Z = L * scale s W * T)
    (hR : R ∈ level Γ (M*r)) (hS : S ∈ valid P Γ M) (hT : T ∈ level Γ M)
    (hu : Rigid Γ (scale s (scale a B)) (scale a E * scale r L * (scale s F)⁻¹)) :
    S ∈ level Γ (M*r) := by
  apply H.refine_level hm hr hs hc hS
  apply hu.transfer (C:=scale s (scale r W)) (R:=scale r T * scale a R) _ _ hm hr
    ((level Γ (M*r)).mul_mem (level_up hT hr) (level_scale hR a)) (level_scale hS.2 s)
  · rw [swap,hx,map_mul,map_mul,swap _ _ Z,hz,map_mul,map_mul,swap _ _ W]
    group
  rw [hy,map_mul,map_mul]
end
end Liouville.Tower
