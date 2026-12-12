import Liouville.RigidCornerBounds

namespace Liouville.Tower.Priming
open Finset ClusterPack
open scoped Classical
noncomputable section
variable {G I : Type} [Group G] {Γ : Subgroup G} {h z : ℕ} {P : Subgroup (ℝ → G)}
  {A B d r K H J u n m N k Y : ℕ} {L C p b : ℝ} {D : Network ℝ I G} {X : State D P Γ}
  {R : Layer Γ h z} {Q : Finset ℕ} {bad : ℝ → Finset ℕ}
  {coord : G → Fin k → ℝ}

open Closure
variable {x y t v : ℝ} {s q : ℕ} {E F U : ℝ → G} {a e f : Point}

/-- One fixed coordinate box has bounded products and inverses. -/
def Growth (coord : G → Fin k → ℝ) :=
  ∀ b : ℝ, ∃ B : ℝ, b ≤ B ∧
    (∀ a e, box coord b a → box coord b e → box coord B (a*e)) ∧
    (∀ a, box coord b a → box coord B a⁻¹)

omit [Group G] in
theorem enlarge {a : G} {u v : ℝ} (ha : box coord u a) (h : u ≤ v) : box coord v a :=
  fun i => (ha i).trans h

theorem Growth.corner (hg : Growth coord) (b : ℝ) :
    ∃ M : ℕ, ∀ B : ℕ, M ≤ B → CornerChart coord b B := by
  obtain ⟨u,h₁,hm,hi⟩ := hg b
  obtain ⟨v,h₂,hn,_⟩ := hg u
  obtain ⟨w,h₃,ho,_⟩ := hg v
  obtain ⟨M,hM⟩ := exists_nat_gt w
  refine ⟨M,fun B hB => ?_⟩
  have hw := hM.le.trans (Nat.cast_le.mpr hB)
  have tri (a e f : G) (ha : box coord b a) (he : box coord b e) (hf : box coord b f) :
      box coord v (a*f*e⁻¹) :=
    hn _ _ (hm _ _ ha hf) (hi _ he)
  exact ⟨fun a e f ha he hf => enlarge (tri a e f ha he hf) (h₃.trans hw),
    fun a e f g ha he hf hg => enlarge
      (ho _ _ (tri a e f ha he hf) (enlarge (hi _ hg) h₂)) hw⟩

theorem Growth.via (hg : Growth coord) (b : ℝ) :
    ∃ M : ℝ, ∀ B : ℝ, M ≤ B → ViaChart coord b B := by
  obtain ⟨u,h₁,_,hi⟩ := hg b
  obtain ⟨v,_,hn,_⟩ := hg u
  refine ⟨v,fun B hB a e ha he => enlarge (hn _ _ (enlarge ha h₁) ?_) hB⟩
  rcases he with h|h
  · exact enlarge h h₁
  simpa using hi _ h

theorem Growth.around (hg : Growth coord) (b u : ℝ) :
    ∃ M : ℝ, ∀ B : ℝ, M ≤ B → AroundChart coord b u B := by
  obtain ⟨v,h₁,_,hi⟩ := hg (max b u)
  obtain ⟨w,h₂,hn,_⟩ := hg v
  obtain ⟨y,_,ho,_⟩ := hg w
  have hb := le_max_left b u
  refine ⟨y,fun B hB a e f ha he hf => ?_⟩
  exact enlarge (ho _ _
    (hn _ _ (hi _ (enlarge ha hb)) (enlarge hf ((le_max_right b u).trans h₁)))
    (enlarge he ((hb.trans h₁).trans h₂))) hB

end
end Liouville.Tower.Priming
