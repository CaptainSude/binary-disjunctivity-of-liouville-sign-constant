import Liouville.TileLaw
namespace Liouville.Residues.Cyclic
open Finset
noncomputable section

def draws (x M : ℕ) := (range M) ×ˢ (Ico x (x^2))

def drawProb (x M W : ℕ) (z : ℕ × ℕ) :=
  roughWeight M W z.1 * (1/((z.2:ℝ)+1) / mass x (x^2))

def drawSite {k : ℕ} (M : ℕ) (z : ℕ × ℕ) (i : Fin k) :=
  z.2+1+i.val*(M+1+z.1)

variable {x M W k : ℕ}

theorem draw_sum (x M W : ℕ) (F : (Fin k → ℕ) → ℝ) :
    ∑ z ∈ draws x M, drawProb x M W z * F (drawSite M z) =
    ∑ q ∈ range M, roughWeight M W q * meanOn x (fun n => F (fun i => n+i.val*(M+1+q))) := by
  unfold draws drawProb drawSite meanOn weightedSum
  rw [sum_product]
  simp only [sum_div,mul_sum]
  apply sum_congr rfl
  intro q _
  apply sum_congr rfl
  intro n _
  ring

theorem draw_total (hx : 2 ≤ x) (hw : 0 < W) (hm : W ≤ M) :
    ∑ z ∈ draws x M, drawProb x M W z = 1 := by
  have hp : 0 < mass x (x^2) := by linarith [harm_lower hx]
  simpa only [mul_one,mean_const hp,rough_total (reduced_pos hw hm)] using
    draw_sum (k := 1) x M W (fun _ => 1)

def rowOf (w : Fin k → Bit) (A G : ℕ → ℝ) (d : ℕ → Label)
    (ha : ∀ n, A n ∈ Set.Icc (0:ℝ) 1) (hg : ∀ n, G n ∈ Set.Icc (0:ℝ) 1)
    (s : Fin k → ℕ) : TileRow k where
  p i := orientSite w G i (s i)
  a i := orientSite w A i (s i)
  d i := orient (decide (w i = 0)) (d (s i))
  prob _ := match_unit _ (hg _)
  remote _ := match_unit _ (ha _)

def pick (x M : ℕ) (r : Fin (draws x M).card) : ℕ × ℕ :=
  ((draws x M).equivFin.symm r).val

theorem pick_sum (x M : ℕ) (F : ℕ × ℕ → ℝ) :
    ∑ r, F (pick x M r) = ∑ z ∈ draws x M, F z := by
  rw [← sum_coe_sort (draws x M) F]
  exact Fintype.sum_equiv (draws x M).equivFin.symm _ _ (fun _ => rfl)

def sampleOf (hx : 2 ≤ x) (hw : 0 < W) (hm : W ≤ M)
    (w : Fin k → Bit) (A G : ℕ → ℝ) (d : ℕ → Label)
    (ha : ∀ n, A n ∈ Set.Icc (0:ℝ) 1) (hg : ∀ n, G n ∈ Set.Icc (0:ℝ) 1) :
    TileSample k where
  size := (draws x M).card
  row r := rowOf w A G d ha hg (drawSite M (pick x M r))
  wt r := drawProb x M W (pick x M r)
  nn r := by
    have hp : 0 < mass x (x^2) := by linarith [harm_lower hx]
    unfold drawProb roughWeight
    split <;> positivity
  total := (pick_sum x M (drawProb x M W)).trans (draw_total hx hw hm)

theorem sample_law (hx : 2 ≤ x) (hw : 0 < W) (hm : W ≤ M)
    (w : Fin k → Bit) (A G : ℕ → ℝ) (d : ℕ → Label)
    (ha : ∀ n, A n ∈ Set.Icc (0:ℝ) 1) (hg : ∀ n, G n ∈ Set.Icc (0:ℝ) 1) :
    SampleLaw x M W (sampleOf hx hw hm w A G d ha hg) (fun r => drawSite M (pick x M r)) := by
  intro F
  exact (pick_sum x M (fun z => drawProb x M W z * F (drawSite M z))).trans (draw_sum x M W F)

end
end Liouville.Residues.Cyclic
