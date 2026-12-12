import Liouville.LatticeGrid
namespace Liouville.LocalSieve
open Finset Collision Sieve
noncomputable section
variable {H : Type} [Group H] {b m a : ℕ}
namespace Grid
variable (G : Grid H b)

def paths : Subgroup (ℝ → H) where
  carrier := {x | ∀ n : ℤ, x n ∈ G.lattice}
  one_mem' := fun _ => G.lattice.one_mem
  mul_mem' := fun h g n => G.lattice.mul_mem (h n) (g n)
  inv_mem' := fun h n => G.lattice.inv_mem (h n)

def Rational (x : ℝ → H) := ∃ p, ∀ n : ℤ, x n = G.value p n

abbrev Code := ZMod G.period → Fin b → ZMod G.period

def realize (c : G.Code) (t : ℝ) : H :=
  G.point fun i => ((c (⌊t⌋ : ℤ) i).val : ℤ)

theorem represent {x : ℝ → H} (hx : G.Rational x) :
    ∃ c : G.Code, (G.realize c)⁻¹*x ∈ G.paths := by
  obtain ⟨p,hp⟩ := hx
  refine ⟨G.word p,?_⟩
  intro n
  change (G.realize (G.word p) n)⁻¹ * x n ∈ G.lattice
  rw [hp]
  apply G.modulus_exists.choose_spec.2
  intro i
  change ((((G.word p (⌊(n:ℝ)⌋ : ℤ) i).val : ℤ) : ZMod G.period)) =
    (((p i).eval n : ℤ) : ZMod G.period)
  rw [Int.floor_intCast,Int.cast_natCast,ZMod.natCast_zmod_val,G.read_word]

theorem size : Fintype.card G.Code = (G.period^b)^G.period := by
  simp [Code,ZMod.card]

theorem dictionary (small : Set (ℝ → H)) (φ : Fin a → H ≃* H)
    (hm : a*(G.period^b)^G.period ≤ m) :
    ∃ M : Models H m, M.small = small ∧ M.lattice = G.paths ∧
      ∀ i, ∀ x, G.Rational x → ∃ c, M.autom c = φ i ∧ (M.rep c)⁻¹*x ∈ M.lattice := by
  classical
  let α := Fin a × G.Code
  have hh : Fintype.card α ≤ m := by simpa only [α,Fintype.card_prod,Fintype.card_fin,G.size] using hm
  let enc : α → Fin m := fun x => Fin.castLE hh (Fintype.equivFin α x)
  have hi : Function.Injective enc := by
    intro x y h
    exact (Fintype.equivFin α).injective (Fin.ext (congrArg (@Fin.val m) h))
  let decode : Fin m → (H ≃* H) × (ℝ → H) := fun j =>
    if h : ∃ x, enc x = j then (φ h.choose.1,G.realize h.choose.2) else (MulEquiv.refl H,1)
  have hd (x : α) : decode (enc x) = (φ x.1,G.realize x.2) := by
    have he : ∃ y, enc y = enc x := ⟨x,rfl⟩
    rw [show decode (enc x) = _ from dif_pos he,hi he.choose_spec]
  refine ⟨⟨small,G.paths,fun j => (decode j).1,fun j => (decode j).2⟩,rfl,rfl,?_⟩
  intro i x hx
  obtain ⟨c,hc⟩ := G.represent hx
  refine ⟨enc (i,c),?_⟩
  simpa only [hd,true_and] using (show φ i = φ i ∧ (G.realize c)⁻¹*x ∈ G.paths from ⟨rfl,hc⟩)
end Grid
end
end Liouville.LocalSieve
