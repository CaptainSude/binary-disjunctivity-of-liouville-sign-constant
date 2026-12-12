import Liouville.Margin

namespace Liouville.Residues
open Filter Topology Finset
noncomputable section

def plus (j : ℕ) : ℝ := if sign j = 1 then 1 else 0

def meanOn (x : ℕ) (f : ℕ → ℝ) := weightedSum x (x^2) f / mass x (x^2)
def mse (x : ℕ) (f : ℕ → ℝ) := meanOn x fun j => (plus j - f j)^2

/-- The signs in chronological order, ending with the currentPlus one. -/
def currentPlus (z : Signs (k+1)) : ℝ := if z (Fin.last k) = 0 then 1 else 0

theorem current_eq (k : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    currentPlus (history 1 (k+1) j) = plus j := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hj
  unfold currentPlus history plus
  simp only [Fin.val_last, show i+1+1+k-(k+1+1) = i by omega, Nat.add_comm 1 i,sign_bit]
  generalize bit i = b
  fin_cases b <;> norm_num

def projectPast (k g : ℕ) (z : Signs (k+g+1)) : Signs k :=
  fun i => z ⟨i.val,by omega⟩

theorem project_eq (k g j : ℕ) :
    projectPast k g (history 1 (k+g+1) j) = earlier 0 k g j := by
  funext i
  dsimp only [projectPast,history,earlier]
  congr 1
  omega

structure HistoryLaw (X : ℕ → ℕ) (l : ℕ) where
  p : Signs l → ℝ
  nn : ∀ z, 0 ≤ p z
  total : ∑ z, p z = 1
  conv : ∀ z, Tendsto (fun n => law (X n) ((X n)^2) (history 1 l) z) atTop (𝓝 (p z))

variable {X : ℕ → ℕ}

theorem StableWindows.current_law (S : StableWindows X) (l : ℕ) :
    Nonempty (HistoryLaw X l) := by
  choose p hp using S.laws l
  have ht (z) : Tendsto (fun n => law (X n) ((X n)^2) (history 1 l) z) atTop (𝓝 (p z)) := by
    have he : history 1 l = fun i => history 0 l (i+1) := by
      funext i j
      simp [history]
    rw [he]
    exact (hp z).congr_dist ((law_shift_diff S.grow (history 0 l) z 1).congr
      (fun _ => dist_comm _ _))
  refine ⟨⟨p,fun z => ge_of_tendsto (ht z) ?_,?_,ht⟩⟩
  · filter_upwards [S.positive] with n hn
    exact law_nonneg _ _ _ hn _
  · apply tendsto_nhds_unique (tendsto_finset_sum univ (fun z _ => ht z))
    apply tendsto_const_nhds.congr'
    filter_upwards [S.positive] with n hn
    exact (law_total _ _ _ hn).symm

structure Predictor (g : ℕ) where
  k : ℕ
  read : Signs k → ℝ

namespace Predictor
variable {g : ℕ} (P : Predictor g)
def run (j : ℕ) := P.read (earlier 0 P.k g j)

def shift {b : ℕ} (_hb : b ≤ g) : Predictor b where
  k := P.k + (g-b)
  read z := P.read (fun i => z ⟨i.val,by omega⟩)

theorem shift_run {b : ℕ} (hb : b ≤ g) : (P.shift hb).run = P.run := by
  funext j
  dsimp only [run,shift,earlier]
  apply congrArg P.read
  funext i
  dsimp
  congr 1
  omega

def mid (Q : Predictor g) : Predictor g where
  k := P.k+Q.k
  read z := (P.read (suffix _ (by omega) z) + Q.read (suffix _ (by omega) z))/2

theorem mid_run (Q : Predictor g) (j : ℕ) : (P.mid Q).run j = (P.run j + Q.run j)/2 := by
  simp only [run,mid,suffix_read]

theorem mse_limit (S : StableWindows X) : ∃ c,
    Tendsto (fun n => mse (X n) P.run) atTop (𝓝 c) := by
  obtain ⟨L⟩ := S.current_law (P.k+g+1)
  let F := fun z => (currentPlus z - P.read (projectPast P.k g z))^2
  refine ⟨∑ z, L.p z * F z,?_⟩
  apply (tendsto_finset_sum univ (fun z _ => (L.conv z).mul_const (F z))).congr'
  filter_upwards [S.positive] with n hn
  unfold mse meanOn
  rw [eq_div_iff hn.ne',mul_comm,← group_words _ _ _ hn F]
  unfold weightedSum
  apply sum_congr rfl
  intro j _
  dsimp only [F,run]
  rw [current_eq _ (by omega),project_eq]

end Predictor
end
end Liouville.Residues
