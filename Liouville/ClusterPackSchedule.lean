import Liouville.ClusterPackDiscard
import Liouville.TowerMarch
namespace Liouville.Tower.Schedule
open Finset ClusterPack
open scoped Classical
noncomputable section

variable {G I : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
  {D : Network ℝ I G} {X : State D P Γ} {Pr : Finset ℕ}
  {J u n m k d Y : ℕ} {p : ℝ} {R : Point → Point → Prop}

def rootCost (d k : ℕ) := 2*cost (2*(18*d)) k
def vertexCost (d k : ℕ) := 2*(18*d)*rootCost d k

variable (A : Schedule X Pr J u n m) (E : Finset Point)
  (h : Window X.A.verts Pr p Y)
  (hR : ∀ x y, R x y → R y x) (hS : Closure k R (A.R 0))
  (hr : ∀ x ∈ X.A.verts ×ˢ Pr, ∀ y ∈ X.A.verts ×ˢ Pr,
    R x y → |x.2*x.1-y.2*y.1| ≤ p/10)
  (hd : 0 < d) (hn : 0 < Pr.card) (hy : 0 < Y)
  (hk : 2*(18*d)*(4*(2*(18*d))*k) ≤ Pr.card)
  (he : Y*Pr.card^2 ≤ d*edges R (X.A.verts ×ˢ Pr))
  (hθ : cost (2*(18*d)) k * A.θ 0 ≤ Pr.card)
  (hexc : E.card * (4*rootCost d k*vertexCost d k) ≤ Pr.card * Y)

include h hR hS hr hd hn hy hk he hθ hexc in
theorem start :
    ∃ U ⊆ Pr, Pr.card ≤ 2*rootCost d k*U.card ∧
      ∀ r ∈ U, Y ≤ 2*vertexCost d k*(A.starts E r).card := by
  obtain ⟨G,hg,ha,hs⟩ := start_primes h hR hS hr hd hn hy hk he
  apply discard (V:=X.A.verts) (a:=rootCost d k) (b:=vertexCost d k)
    E (A.large 0) hy hg ha _ hexc
  intro r hgood
  obtain ⟨H,hh,hb,hlarge⟩ := hs r hgood
  refine ⟨H,hh,hb,?_⟩
  intro x hx
  obtain ⟨B,hB,hx,hc,hb⟩ := hlarge x hx
  have hp : 0 < cost (2*(18*d)) k := by unfold cost; positivity
  exact ⟨B,mem_allLarge.mpr ⟨hB,Nat.le_of_mul_le_mul_left (hθ.trans hb) hp,hc⟩,hx⟩

include h hy in
theorem vertex_count : X.A.verts.card ≤ 3*Y := by
  apply le_trans _ (show 2*Y+1 ≤ 3*Y by omega)
  rw [← card_range (2*Y+1)]
  apply card_le_card_of_injOn (fun x => ⌊x⌋₊)
  · intro x hx
    obtain ⟨hl,hu⟩ := h.range _ hx
    apply mem_range.mpr
    rw [Nat.floor_lt hl]
    push_cast
    linarith
  intro x hx y hy he
  have h₁ := Nat.floor_le (h.range _ hx).1
  have h₂ := Nat.floor_le (h.range _ hy).1
  have h₃ := Nat.lt_floor_add_one x
  have h₄ := Nat.lt_floor_add_one y
  change ⌊x⌋₊ = ⌊y⌋₊ at he
  rw [he] at h₁ h₃
  exact h.separated _ hx _ hy (abs_lt.mpr ⟨by linarith,by linarith⟩)

include h hR hS hr hd hn hy hk he hθ hexc in
theorem start_density {β : ℝ} (hβ : β*(6*(vertexCost d k:ℝ)) ≤ 1) :
    ∃ U ⊆ Pr, Pr.card ≤ 2*rootCost d k*U.card ∧
      ∀ r ∈ U, β*X.A.verts.card ≤ ((A.starts E r).card:ℝ) := by
  obtain ⟨U,hu,hn,hs⟩ := A.start E h hR hS hr hd hn hy hk he hθ hexc
  refine ⟨U,hu,hn,?_⟩
  intro r hr
  have h₁ : X.A.verts.card ≤ 6*vertexCost d k*(A.starts E r).card := by
    linarith only [vertex_count h hy,hs r hr]
  have h₂ : (X.A.verts.card : ℝ) ≤ 6*(vertexCost d k:ℝ)*(A.starts E r).card := by
    exact_mod_cast h₁
  have hp : 0 < 6*(vertexCost d k:ℝ) := by unfold vertexCost rootCost cost; positivity
  apply le_of_mul_le_mul_left _ hp
  linarith only [h₂,mul_le_mul_of_nonneg_right hβ (Nat.cast_nonneg X.A.verts.card)]

end
end Liouville.Tower.Schedule
