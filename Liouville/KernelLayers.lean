import Liouville.FilteredPaths
namespace Liouville.Subgrid
open Interval
noncomputable section
variable {k d m : ℕ} {G : Type} [Group G] {S : System k G} {C : ℝ}

theorem word_coe (H : Subgroup G) (l : List (Fin k → ℕ)) (g : Path k H) (n) :
    (diffWord l g n:G) = diffWord l (fun x => (g x:G)) n := by
  induction l generalizing g with
  | nil => rfl
  | cons h l ih =>
    rw [diffWord,diffWord,ih]
    rfl

def Layers.lower (P : Layers S) (D : Direction G) (m : ℕ) :
    Layers (S.lower D m) where
  group i := (P.group i).comap D.kernel.subtype
  decreasing := fun _ _ h _ hx => P.decreasing h hx
  paths := by
    intro g
    change (fun n => (g n:G)) ∈ S.paths ↔ ∀ l n, (diffWord l g n:G) ∈ P.group l.length
    simp only [P.paths,word_coe]

def FilteredTower (k : ℕ) : ℕ → ∀ {G : Type} [Group G] {S : System k G}, Layers S → Prop
  | 0, G, _, _, _ => Subsingleton G
  | n+1, _, _, _, P => ∀ η : ℝ, 0 < η →
      ∃ (B d m : ℕ) (L C : ℝ) (A : Fin B → AxisData P d m C),
        0 < m ∧ 1 ≤ L ∧ 0 ≤ C ∧
        EqualSide (fun i => (A i).horizontal) η L ∧
        ∀ i, FilteredTower k n (P.lower
          ((A i).D.scaleBy (clearing k d) (zero_lt_one.trans_le (clearing_ge k d)))
          (m*multiplier k d))

theorem FilteredTower.descent {n : ℕ} {P : Layers S} (h : FilteredTower k n P) :
    Descent k n S := by
  induction n generalizing G with
  | zero => exact h
  | succ n ih =>
    rw [FilteredTower] at h
    rw [Descent]
    intro η he
    obtain ⟨B,d,m,L,C,A,hm,hl,hc,ht,hs⟩ := h η he
    exact ⟨B,d,m*multiplier k d,L,C,fun i => (A i).horizontal.cleared hc,
      Nat.mul_pos hm (multiplier_pos _ _),hl,hc,
      ht.list hc (fun _ hg i => (A i).reads hg),fun i => ih (hs i)⟩

end
end Liouville.Subgrid
