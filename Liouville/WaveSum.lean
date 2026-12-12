import Liouville.ClassTwoBridge
namespace Liouville.Abelian
open Finset
noncomputable section

abbrev Point (b : ℕ) := Fin b → ℝ × ℝ
def wrap {b : ℕ} (a : Fin b → ℝ) : Point b := fun j => (Real.cos (a j), Real.sin (a j))

structure Wave (b : ℕ) where
  amp : ℝ
  freq : Fin b → ℝ
  angle : ℝ

variable {b : ℕ}

def Wave.val (W : Wave b) (a : Fin b → ℝ) := W.amp * Real.cos (W.freq ⬝ᵥ a + W.angle)

def Waves (f : Point b → ℝ) :=
  ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (P : I → Wave b),
    ∀ a, f (wrap a) = ∑ i, (P i).val a

theorem one_wave {f : Point b → ℝ} (W : Wave b) (h : ∀ a, f (wrap a) = W.val a) :
    Waves f := by
  refine ⟨Unit,inferInstance,inferInstance,fun _ => W,fun a => ?_⟩
  simpa using h a

theorem const_wave (c : ℝ) : Waves (b := b) (fun _ => c) :=
  one_wave ⟨c,0,0⟩ (by intro a; simp [Wave.val])

variable {f g : Point b → ℝ}

theorem Waves.add (hf : Waves f) (hg : Waves g) : Waves (fun x => f x+g x) := by
  obtain ⟨I,hI,hi,P,hp⟩ := hf
  obtain ⟨J,hJ,hj,Q,hq⟩ := hg
  refine ⟨I ⊕ J,inferInstance,inferInstance,Sum.elim P Q,fun a => ?_⟩
  dsimp only
  rw [Fintype.sum_sum_type,hp,hq]
  rfl

def productWave (W V : Wave b) (s : Bool) : Wave b :=
  if s then ⟨W.amp*V.amp/2,W.freq+V.freq,W.angle+V.angle⟩
  else ⟨W.amp*V.amp/2,W.freq-V.freq,W.angle-V.angle⟩

theorem product_val (W V : Wave b) (a : Fin b → ℝ) :
    W.val a * V.val a = ∑ s : Bool, (productWave W V s).val a := by
  rw [Fintype.sum_bool]
  simp only [productWave,Wave.val,if_true,Bool.false_eq_true,if_false,add_dotProduct,sub_dotProduct]
  rw [show W.freq ⬝ᵥ a + V.freq ⬝ᵥ a + (W.angle+V.angle) =
        W.freq ⬝ᵥ a + W.angle + (V.freq ⬝ᵥ a + V.angle) by ring,
      show W.freq ⬝ᵥ a - V.freq ⬝ᵥ a + (W.angle-V.angle) =
        W.freq ⬝ᵥ a + W.angle - (V.freq ⬝ᵥ a + V.angle) by ring,
      Real.cos_add (W.freq ⬝ᵥ a + W.angle),Real.cos_sub (W.freq ⬝ᵥ a + W.angle)]
  ring

theorem Waves.mul (hf : Waves f) (hg : Waves g) : Waves (fun x => f x*g x) := by
  obtain ⟨I,hI,hi,P,hp⟩ := hf
  obtain ⟨J,hJ,hj,Q,hq⟩ := hg
  refine ⟨I × J × Bool,inferInstance,inferInstance,
    fun i => productWave (P i.1) (Q i.2.1) i.2.2,fun a => ?_⟩
  dsimp only
  rw [hp,hq,sum_mul_sum]
  simp only [Fintype.sum_prod_type,product_val]

end
end Liouville.Abelian
