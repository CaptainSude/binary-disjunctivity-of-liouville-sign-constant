import Liouville.LocalFactors
namespace Liouville.LocalSieve
open Finset Collision Sieve
noncomputable section
variable {S H : Type} [Group S] [Group H]

theorem same_fibres {p q : S →* H} (h : p.ker ≤ q.ker) {x y : S} (he : p x = p y) :
    q x = q y := by
  have ht : x*y⁻¹ ∈ p.ker := by simp [MonoidHom.mem_ker,he]
  simpa [MonoidHom.mem_ker,mul_inv_eq_one] using h ht

theorem graph_map {p q : S →* H} (hp : Function.Surjective p) (hq : Function.Surjective q)
    (h : p.ker = q.ker) : ∃ φ : H ≃* H, ∀ x, q x = φ (p x) := by
  let f := Function.surjInv hp
  have hf (x) : p (f x) = x := Function.surjInv_eq hp x
  let g : H →* H := {
    toFun := fun x => q (f x)
    map_one' := (same_fibres h.le ((hf 1).trans (map_one p).symm)).trans (map_one q)
    map_mul' := fun x y => by
      rw [← map_mul]
      apply same_fibres h.le
      rw [map_mul,hf,hf,hf] }
  have hg (x) : q x = g (p x) := same_fibres h.le (hf (p x)).symm
  have hi : Function.Injective g := by
    intro x y he
    exact (hf x).symm.trans ((same_fibres h.ge (x := f x) (y := f y) he).trans (hf y))
  have hs : Function.Surjective g := by
    intro y
    obtain ⟨x,rfl⟩ := hq y
    exact ⟨p x,(hg x).symm⟩
  exact ⟨MulEquiv.ofBijective g ⟨hi,hs⟩,hg⟩

def act (φ : H ≃* H) (u : ℝ → H) := fun t => φ (u t)

theorem transport {p q : S →* H} {φ : H ≃* H} (hφ : ∀ s, q s = φ (p s))
    {u : ℝ → S} {x y e f r s : ℝ → H}
    (hx : x = e*(p ∘ u)*r) (hy : y = f*(q ∘ u)*s) :
    y = (f*(act φ e)⁻¹)*act φ x*((act φ r)⁻¹*s) := by
  rw [hx,hy]
  funext t
  simp only [Pi.mul_apply,Pi.inv_apply,act,Function.comp_apply,hφ,map_mul]
  group
end
end Liouville.LocalSieve
