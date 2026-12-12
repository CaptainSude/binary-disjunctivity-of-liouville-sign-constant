import Liouville.HorizontalTransfer
namespace Liouville.Collision
open Filter Topology Polynomial Finset
noncomputable section

variable {b n : ℕ} {K : ℝ} {G : ℕ → Mesh}

structure Original (D : Fields G b n K) where
  I : ℕ → ℕ → Set ℝ
  g : ℕ → ℕ → (Fin b → ℤ) → ℝ[X]
  scale : ∀ i x m (q : ℕ), g i x (q • m) = C (q:ℝ) * g i x m
  compare : ∀ m : Fin b → ℤ, m ≠ 0 → ∃ (d q : ℕ) (R E : ℝ), 0 < q ∧ 1 ≤ R ∧
    ∀ᶠ i in atTop, ∀ v, ∀ x, ∀ hx : x ∈ (G i).S,
      Pullback (g i x m) (I i x) (fun t => liftZ m ⬝ᵥ (D.data i v x hx).a t) d q R E

namespace Original
variable {D : Fields G b n K} (O : Original D)

def Exclusion :=
  ∀ m : Fin b → ℤ, m ≠ 0 → ∀ (d : ℕ) (H τ : ℝ), 0 < τ →
    ∀ᶠ i in atTop, ∀ T ⊆ (G i).S, τ*(G i).Y < (T.card:ℝ) →
      ∃ x ∈ T, ¬ Horizontal (O.g i x m) (O.I i x) d H

theorem incompatible (he : O.Exclusion) (ho : D.Obstruction) : False := by
  obtain ⟨m,τ,φ,s,hm,hτ,hφ,hd,hb⟩ := ho
  obtain ⟨d,q,R,E,hq,hr,hc⟩ := O.compare m hm
  obtain ⟨B,hB⟩ := hb R hr
  have hn : q • m ≠ 0 := by
    intro hz
    apply hm
    ext j
    have hh := congrFun hz j
    simp only [Pi.smul_apply,nsmul_eq_mul,Pi.zero_apply,mul_eq_zero] at hh
    exact hh.resolve_left (by positivity)
  have hx := he _ hn d (q*(E+|B| * R)+1) τ hτ
  obtain ⟨i,hi,hj,hu⟩ := (hB.and (hφ.eventually (hc.and hx))).exists
  obtain ⟨x,hx,hl⟩ := hu _ (s i).inside (hd i).1
  apply hl
  rw [O.scale]
  exact (hj (s i).v x ((s i).inside hx)).transfer hr (hi x hx)

end Original

def Nonabelian (G : ℕ → Mesh) :=
  ∃ (b n : ℕ) (K : ℝ) (D : Fields G b n K) (O : Original D), O.Exclusion

theorem Nonabelian.impossible (h : Nonabelian G) (hg : Mesh.MixingSequence G) : False := by
  obtain ⟨b,n,K,D,O,he⟩ := h
  exact O.incompatible he (D.obstruction hg.propagate hg.2.2)

end
end Liouville.Collision
