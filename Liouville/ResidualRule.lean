import Liouville.ClosedLibrary
namespace Liouville
open Windows Residues Filter
noncomputable section
namespace Generated

def width : Formula ℚ → ℕ
  | .atom i => i+1
  | .add u v | .mul u v => max (width u) (width v)
  | .scale _ u | .cut u => width u

theorem eval_agree (g h : ℕ → Rows) (u : Formula ℚ)
    (ha : ∀ i < width u, g i = h i) :
    eval g Rat.cast u = eval h Rat.cast u := by
  induction u with
  | atom i => exact ha i (Nat.lt_succ_self _)
  | add u v hu hv | mul u v hu hv =>
    rw [eval,eval,hu (fun i hi => ha i (lt_of_lt_of_le hi (le_max_left _ _))),
      hv (fun i hi => ha i (lt_of_lt_of_le hi (le_max_right _ _)))]
  | scale _ u hu | cut u hu => rw [eval,eval,hu ha]

end Generated

namespace OrbitPredictor
open Generated

structure Query where
  layer : ℕ
  source : ℕ
  approx : ℕ
  scale : ℚ
  size : ℕ
  group : Fin (size+1)
  complexity : ℕ
deriving Countable

def sample (f : ℕ → Entry) (i m : ℕ) : Rows :=
  (seq (fun j => if i ≤ (f j).1 then (f j).2 else 0) m).val

theorem sample_agree (f g : ℕ → Entry) (i m : ℕ)
    (h : ∀ j < width (enumerate m), f j = g j) : sample f i m = sample g i m := by
  apply congrArg clipRow
  apply eval_agree
  intro j hj
  rw [h j hj]

def residual (a : ℝ) (Y : ℕ → ℕ) (q : Query) (f : ℕ → Entry) : Rows :=
  fun n => groupLift (bin (colours a (Nat.succ_pos q.size) (Y n)) q.group)
    (sample f q.layer q.source n) - (q.scale : ℝ) • sample f (q.layer+1) q.approx n

def witnessRule (a : ℝ) (Y : ℕ → ℕ) (pick : ℕ → ℕ → Rows → Rows) : Rule Query Entry where
  run q f := (q.layer+1,pick (q.layer+1) q.complexity (residual a Y q f))
  width q := max (width (enumerate q.source)) (width (enumerate q.approx))
  finite := by
    intro q f g h
    unfold residual
    rw [sample_agree f g q.layer q.source (fun j hj => h j (lt_of_lt_of_le hj (le_max_left _ _))),
      sample_agree f g (q.layer+1) q.approx (fun j hj => h j (lt_of_lt_of_le hj (le_max_right _ _)))]

variable {k : ℕ} {X : ℕ → ℕ} {Q : Marks} {P : OrbitPredictor k X Q}
    {hx : Tendsto X atTop atTop} {S : SeedLimits (P.predictor hx)}

theorem witness_library (pick : ℕ → ℕ → Rows → Rows)
    (hp : ∀ i c r, Bounded (pick i c r) 1 ∧ LocalRows P.a (X ∘ S.φ) (pick i c r)) :
    ∃ L : P.Library hx S, (∀ j, L.entries j = (0,P.g ∘ S.φ) ∨
      ∃ c r, (L.entries j).2 = pick (L.depth j) c r) ∧ ∀ q : Query, ∃ j,
      (L.atoms.basis hx).selected L.depth (q.layer+1) j =
      pick (q.layer+1) q.complexity (residual P.a (X ∘ S.φ) q L.entries) := by
  obtain ⟨L,hor,hL⟩ := closed_library (P := P) (hx := hx) (S := S)
    (witnessRule P.a (X ∘ S.φ) pick) (fun _ _ => hp _ _ _)
  refine ⟨L,?_,fun q => ?_⟩
  · intro j
    rcases hor j with h | ⟨q,f,h⟩
    · exact .inl h
    have hd : L.depth j = q.layer+1 := congrArg Prod.fst h
    rw [hd]
    exact .inr ⟨q.complexity,residual P.a (X ∘ S.φ) q f,congrArg Prod.snd h⟩
  obtain ⟨j,hj⟩ := hL q
  refine ⟨j+1,?_⟩
  have hd : L.depth (j+1) = q.layer+1 := congrArg Prod.fst hj
  rw [Basis.selected,hd,if_pos le_rfl]
  exact congrArg Prod.snd hj

end OrbitPredictor
end
end Liouville
