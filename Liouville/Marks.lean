import Liouville.Past

namespace Liouville.Residues
open Filter Topology Finset
noncomputable section

abbrev Tape := ℕ → Label
abbrev Marks := ℕ → Tape

def markedSite (a : Label) : ℝ := if a = 0 then 0 else 1
def merge (a b : Label) : Label := if a = 0 then b else a
def combine (u v : Marks) : Marks := fun n j => merge (u n j) (v n j)

def truth (j : ℕ) : Label := if sign j = 1 then 1 else 2
def ExactMarks (u : Marks) := ∀ n j, u n j = 0 ∨ u n j = truth j

theorem ExactMarks.combine_valid {u v : Marks} (hu : ExactMarks u) (hv : ExactMarks v) :
    ExactMarks (combine u v) := by
  intro n j
  unfold combine merge
  split
  · exact hv n j
  · exact hu n j

theorem miss_merge (a b c d : Label) :
    miss (merge a b) (merge c d) ≤ miss a c + miss b d := by
  unfold miss
  split_ifs <;> first | norm_num1; done | grind

def suffix {k : ℕ} (m : ℕ) (h : k ≤ m) (z : Signs m) : Signs k :=
  fun i => z ⟨m-k+i.val,by omega⟩

theorem suffix_read {k : ℕ} (m : ℕ) (h : k ≤ m) (j gap : ℕ) :
    suffix m h (earlier 0 m gap j) = earlier 0 k gap j := by
  funext i
  dsimp only [suffix,earlier]
  congr 1
  omega

theorem sum_control {x y : ℕ} {f g h : ℕ → ℝ} (he : ∀ j, f j ≤ g j + h j) :
    weightedSum x y f ≤ weightedSum x y g + weightedSum x y h := by
  unfold weightedSum
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (he _) (by positivity)

variable {X : ℕ → ℕ} {u v : Marks}

theorem PastApprox.combine_valid (hu : PastApprox X u) (hv : PastApprox X v) :
    PastApprox X (combine u v) := by
  intro δ hd gap
  obtain ⟨k,f,hf⟩ := hu (δ/2) (by positivity) gap
  obtain ⟨l,g,hg⟩ := hv (δ/2) (by positivity) gap
  refine ⟨k+l,fun z => merge (f (suffix (k+l) (by omega) z))
    (g (suffix (k+l) (by omega) z)),?_⟩
  filter_upwards [hf,hg] with n hn hm
  simp only [suffix_read,combine]
  refine (sum_control (fun j => miss_merge (f (earlier 0 k gap j))
    (g (earlier 0 l gap j)) (u n j) (v n j))).trans ?_
  linarith

def cover (x : ℕ) (w : Tape) :=
  weightedSum x (x^2) (fun j => markedSite (w j)) / mass x (x^2)

theorem cover_unit {x : ℕ} (hx : 0 < mass x (x^2)) (w : Tape) :
    cover x w ∈ Set.Icc (0:ℝ) 1 := by
  unfold cover weightedSum
  constructor
  · apply div_nonneg _ hx.le
    apply sum_nonneg
    intro i _
    dsimp only [markedSite]
    split <;> positivity
  · apply (div_le_iff₀ hx).mpr
    rw [one_mul]
    apply sum_le_sum
    intro i _
    dsimp only [markedSite]
    split <;> simp; positivity

theorem cover_mono {x : ℕ} (hx : 0 < mass x (x^2)) {a b : Tape}
    (he : ∀ j, markedSite (a j) ≤ markedSite (b j)) : cover x a ≤ cover x b := by
  apply div_le_div_of_nonneg_right _ hx.le
  apply sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (he _) (by positivity)

theorem merge_left (a b : Label) : markedSite a ≤ markedSite (merge a b) := by
  unfold markedSite merge
  split_ifs <;> norm_num

theorem merge_right (a b : Label) : markedSite b ≤ markedSite (merge a b) := by
  unfold markedSite merge
  split_ifs <;> norm_num

def diff (x : ℕ) (a b : Tape) :=
  weightedSum x (x^2) (fun j => miss (a j) (b j)) / mass x (x^2)

theorem cover_dist {x : ℕ} (hx : 0 < mass x (x^2)) (a b : Tape) :
    dist (cover x a) (cover x b) ≤ diff x a b := by
  rw [Real.dist_eq,abs_sub_le_iff]
  unfold cover diff
  constructor <;> rw [← sub_div] <;> apply div_le_div_of_nonneg_right _ hx.le <;>
    apply sub_le_iff_le_add.mpr <;> apply sum_control <;> intro j <;>
    dsimp only [miss,markedSite] <;> split_ifs <;> first | norm_num1; done | grind

theorem diff_union (hu : ExactMarks u) (hv : ExactMarks v) (x n : ℕ) :
    diff x (u n) (v n) = 2*cover x (combine u v n) - cover x (u n) - cover x (v n) := by
  unfold diff cover weightedSum
  rw [← mul_div_assoc,← sub_div,← sub_div,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  have he (a b : Label) (ha : a = 0 ∨ a = truth (i+1)) (hb : b = 0 ∨ b = truth (i+1)) :
      miss a b = 2 * markedSite (merge a b) - markedSite a - markedSite b := by
    generalize truth (i+1) = t at *
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
      simp [miss,markedSite,merge] <;> split_ifs <;> norm_num <;> grind
  dsimp only [combine]
  rw [he _ _ (hu _ _) (hv _ _)]
  ring

end
end Liouville.Residues
