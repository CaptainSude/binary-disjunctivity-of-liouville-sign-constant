import Liouville.LongRate
namespace Liouville
open Filter Topology Residues
noncomputable section

def readMark (d : Label) : ℝ := if d = 0 then 0 else if d = 1 then 1 else -1

theorem read_truth (j : ℕ) : readMark (truth j) = sign j := by
  have h := sign_abs j
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp h with h|h <;>
    norm_num [truth,h,readMark]
  simp +decide

theorem read_abs (d : Label) : |readMark d| = markedSite d := by
  unfold readMark markedSite
  split_ifs <;> norm_num

theorem read_error (a b : Label) : |readMark a - readMark b| ≤ 2*miss b a := by
  by_cases h : b = a
  · simp [miss,h]
  rw [miss,if_neg h]
  apply (abs_sub _ _).trans
  rw [read_abs,read_abs]
  unfold markedSite
  split_ifs <;> norm_num

def readTape (D : Tape) (j : ℕ) := readMark (D j)

theorem read_distance {x : ℕ} (hp : 0 < mass x (x^2)) (D Q : Tape) :
    meanOn x (fun j => |readTape D j - readTape Q j|) ≤ 2*diff x Q D := by
  change _ ≤ 2*meanOn x (fun j => miss (Q j) (D j))
  rw [← mean_mul]
  exact mean_mono hp fun j _ => read_error _ _

structure SeedTests (B X j : ℕ) (g : ℕ → ℝ) (corr ε : ℝ) where
  I : Type
  [fi : Fintype I]
  [di : DecidableEq I]
  p : I → ℕ
  band : BandSize p B j
  coprime : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j)
  period : (1/((X:ℝ)+1)) * (∏ i, p i : ℕ) ≤ mass X (X^2) * ε
  N : Type
  [fn : Fintype N]
  index : ℕ → N
  net : N → Fin B → ℝ
  bounded : ∀ a i, |net a i| ≤ 1
  close : ∀ n i, |net (index n) i - g (n+i.val)| ≤ ε
  complexity : Real.log (Fintype.card N) / B ≤ ε/2
  representative : weightedSum X (X^2) (fun n => sign n * g n * indicator p j n) ≤
    mass X (X^2) * (rowMean p j 0 * corr + ε)

attribute [local instance] SeedTests.fi SeedTests.di SeedTests.fn

theorem LowRate.seed {X B : ℕ → ℕ} {D : Marks} {g : ℕ → ℕ → ℝ} {j : ℕ}
    {m d corr ε : ℝ} (h : LowRate X D) (hv : ExactMarks D) (hx : Tendsto X atTop atTop)
    (hb : Tendsto B atTop atTop)
    (hs : Tendsto (fun n => (B n:ℝ)/((X n:ℝ)+1)) atTop (𝓝 0)) (he : 0 < ε)
    (hc : Tendsto (fun n => cover (X n) (D n)) atTop (𝓝 m))
    (hg : ∀ n t, |g n t| ≤ 1)
    (hd : ∀ᶠ n in atTop, meanOn (X n) (fun t => |readTape (D n) t - g n t|) ≤ d+ε)
    (ht : ∃ᶠ n in atTop, Nonempty (SeedTests (B n) (X n) j (g n) corr ε)) :
    Nonempty (SeedWindow j m d corr ε) := by
  have hsize : Tendsto (fun n => 1/(B n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hb)
  obtain ⟨n,⟨W⟩,hr,hx',hc',hb',hd'⟩ := (ht.and_eventually ((h.growing hx hb hs he).and
    ((hx.eventually (eventually_ge_atTop 2)).and (((tendsto_order.mp hc).1 (m-ε)
      (by linarith)).and (((tendsto_order.mp hsize).2 ε he).and hd))))).exists
  have hp : 0 < mass (X n) (X n^2) := by linarith [harm_lower hx']
  refine ⟨⟨W.I,B n,X n,X n^2,W.p,W.band,W.coprime,hp,hb'.le,W.period,
    readTape (D n),g n,?_,hg n,?_,?_,?_,W.representative⟩⟩
  · intro t
    rcases hv n t with hh|hh
    · left; simp [readTape,hh,readMark]
    · right; simp [readTape,hh,read_truth]
  · simp only [readTape,read_abs]
    rw [mul_comm]
    exact (le_div_iff₀ hp).mp hc'.le
  · rw [mul_comm]
    exact (div_le_iff₀ hp).mp hd'
  · exact ⟨Fin (B n) → Label,W.N,hp,labels (D n) (B n),fun w i => readMark (w i),
      fun _ _ => rfl,W.index,W.net,W.bounded,W.close,hr,W.complexity⟩

end
end Liouville
