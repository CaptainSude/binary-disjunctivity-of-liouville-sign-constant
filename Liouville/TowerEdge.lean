import Liouville.TowerSimultaneous
namespace Liouville.Tower
open Finset LocalSieve
noncomputable section
variable {G : Type} [Group G] {Γ : Subgroup G} {a b M r : ℕ} {g h : ℝ → G}

variable {P : Subgroup (ℝ → G)} {s p q : ℕ}

theorem copied_edge (H : System P Γ) (hm : 0 < M) (hr : 0 < r)
    (hs : 0 < s) (hc : s.Coprime r)
    {B D U V e E F L R S T Z : ℝ → G}
    (edge : scale q B = e * scale p D * S)
    (hx : scale s B = E * scale r U * R) (hy : scale s D = F * scale r V * T)
    (copy : scale q U = L * scale p V * Z)
    (hR : R ∈ level Γ (M*r)) (hT : T ∈ level Γ (M*r))
    (hS : S ∈ valid P Γ M) (hZ : Z ∈ level Γ M)
    (hu : Rigid Γ (scale s (scale q B))
      (scale q E * scale r L * (scale p F)⁻¹ * (scale s e)⁻¹)) :
    S ∈ level Γ (M*r) := by
  apply H.refine_level hm hr hs hc hS
  apply hu.transfer (C:=scale s (scale p D))
    (R:=(scale p T)⁻¹ * scale r Z * scale q R) _ _ hm hr _ (level_scale hS.2 s)
  · rw [swap _ _ B,hx,map_mul,map_mul,swap _ _ U,copy,map_mul,map_mul,
      swap _ _ D,hy,map_mul,map_mul,swap _ _ V]
    group
  · rw [edge,map_mul,map_mul]
  exact (level Γ (M*r)).mul_mem ((level Γ (M*r)).mul_mem
    ((level Γ (M*r)).inv_mem (level_scale hT p)) (level_up hZ hr)) (level_scale hR q)

theorem preserve (H : System P Γ) (hm : 0 < M) (hr : 0 < r)
    (hs : 0 < s) (hc : s.Coprime r) (hp : 0 < p) (hq : 0 < q)
    {X Y θ φ U V e E F L R γ T Z : ℝ → G}
    (edge : scale q X = e * scale p Y * γ)
    (hx : scale s (X*θ) = E * scale r U * R) (hy : scale s (Y*φ) = F * scale r V * T)
    (copy : scale q U = L * scale p V * Z)
    (hR : R ∈ level Γ (M*r)) (hT : T ∈ level Γ (M*r))
    (hθ : θ ∈ valid P Γ M) (hφ : φ ∈ valid P Γ M)
    (hγ : γ ∈ valid P Γ M) (hZ : Z ∈ level Γ M)
    (hu : Rigid Γ (scale s (scale q X))
      (scale q E * scale r L * (scale p F)⁻¹ * (scale s e)⁻¹)) :
    ∃ S ∈ valid P Γ (M*r), scale q (X*θ) = e * scale p (Y*φ) * S := by
  let S := (scale p φ)⁻¹ * γ * scale q θ
  have hv : S ∈ valid P Γ M := (valid P Γ M).mul_mem
    ((valid P Γ M).mul_mem ((valid P Γ M).inv_mem (H.scaled hφ hp)) hγ) (H.scaled hθ hq)
  have ht : scale q (X*θ) = e * scale p (Y*φ) * S := by
    rw [map_mul,map_mul,edge]
    unfold S
    group
  refine ⟨S,⟨hv.1,?_⟩,ht⟩
  apply copied_edge H hm hr hs hc ht hx hy copy hR hT hv hZ
  rw [map_mul,map_mul]
  exact hu.adjusted (level_one hm (level_scale (level_scale hθ.2 q) s))
end
end Liouville.Tower
