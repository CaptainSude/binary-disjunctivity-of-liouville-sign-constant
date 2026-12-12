import Liouville.Remote
import Liouville.Digits

namespace Liouville.Residues
noncomputable section
open Finset Filter Topology

theorem entropy_equiv {U V : Type} [Fintype U] [Fintype V] (e : U ≃ V)
    (X Y : ℕ) (u : ℕ → U) :
    entropy X Y (e ∘ u) = entropy X Y u := by
  symm
  apply Fintype.sum_equiv e
  intro x
  have he : law X Y (e ∘ u) (e x) = law X Y u x := by
    unfold law
    congr 2
    funext n
    dsimp only [Function.comp_apply]
    split_ifs with h h2 h3
    · rfl
    · exact (h2 (e.injective h)).elim
    · exact (h (congrArg e h3)).elim
    · rfl
  rw [he]

abbrev Signs (l : ℕ) := Fin l → Bit

/-- The l signs ending just before n+b. Truncation before the sequence
starts is irrelevant on windows with X larger than the fixed offsets. -/
def history (b l n : ℕ) : Signs l := fun i => bit (n+b+i.val-(l+1))

def cut (p l : ℕ) : Signs (p+l) ≃ Signs p × Signs l :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bit)).trans
    (Equiv.sumArrowEquivProdArrow (Fin p) (Fin l) Bit)

theorem cut_history (b p l : ℕ) :
    cut p l ∘ history b (p+l) =
      fun n => (fun i : Fin p => bit (n+b+i.val-(p+l+1)), history b l n) := by
  funext n
  apply Prod.ext
  · funext i
    rfl
  · funext i
    change bit (n+b+(p+i.val)-(p+l+1)) = bit (n+b+i.val-(l+1))
    congr 1
    omega

def earlier (b p l n : ℕ) : Signs p := fun i => bit (n+b+i.val-(p+l+1))

theorem adjacent (X Y b p l : ℕ) :
    sharedInfo X Y (earlier b p l) (history b l) =
      entropy X Y (earlier b p l) + entropy X Y (history b l) -
        entropy X Y (history b (p+l)) := by
  unfold sharedInfo
  rw [← entropy_equiv (cut p l) X Y (history b (p+l)),cut_history]
  rfl

/-- A window of radius r around each of a sites fits in the right block.
The left block ends just before n-r. -/
def historyCost (X Y a r p : ℕ) (d : ℕ → Label)
    (f : Signs p → Block a) (g : Signs (a+2*r) → Block a) (t : ℝ) :=
  entropy X Y (earlier (a+r) p (a+2*r)) + entropy X Y (history (a+r) (a+2*r)) -
  entropy X Y (history (a+r) (p+(a+2*r))) + 2*Real.log 2 + a*(4*t) +
  pairErrors X Y (labels d a) (f ∘ earlier (a+r) p (a+2*r))
    (g ∘ history (a+r) (a+2*r)) * (-Real.log t)

theorem history_bound {X Y : ℕ} (h : 0 < mass X Y) (a r p : ℕ) (d : ℕ → Label)
    (f : Signs p → Block a) (g : Signs (a+2*r) → Block a) {t : ℝ} (ht : 0 < t) :
    entropy X Y (labels d a) ≤ historyCost X Y a r p d f g t := by
  unfold historyCost
  rw [← adjacent]
  exact remote_entropy h _ _ _ f g ht

structure HistoryCode (X Y a : ℕ) (d : ℕ → Label) where
  r : ℕ
  p : ℕ
  past : Signs p → Block a
  localSign : Signs (a+2*r) → Block a
  t : ℝ
  pos : 0 < t

namespace HistoryCode
variable {X Y a : ℕ} {d : ℕ → Label} (C : HistoryCode X Y a d)

def cost := historyCost X Y a C.r C.p d C.past C.localSign C.t

def longCost (m : ℕ) :=
  (m:ℝ) * (C.cost + Real.log 2 +
    (1/((X:ℝ)+1) * ((2*(m*a):ℕ):ℝ) * (Real.log 2 + a * Real.log 3)) / mass X Y)

theorem bound (h : 0 < mass X Y) {B m : ℕ} (he : B = m*a) :
    entropy X Y (labels d B) ≤ C.longCost m := by
  refine (chunks_bound h d he).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add_right (add_le_add_right
    (history_bound h _ _ _ d C.past C.localSign C.pos) _) _) (Nat.cast_nonneg _)

end HistoryCode

/-- An entropy profile with successive increments at least h has shared
information bounded by the excess of the shorter local block over h*l,
uniformly in the length p of the past. -/
theorem profile_gap (H : ℕ → ℝ) (h : ℝ) (step : ∀ n, H n + h ≤ H (n+1))
    (p l : ℕ) : H p + H l - H (p+l) ≤ H l - l*h := by
  suffices H p + l*h ≤ H (p+l) by linarith
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Nat.cast_succ, ← Nat.add_assoc]
    linarith [step (p+l)]

end
end Liouville.Residues
