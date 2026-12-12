import Liouville.Recenter
namespace Liouville.Residues
open Filter Topology Finset
noncomputable section

variable {X : ℕ → ℕ} {S : StableWindows X} {k : ℕ}
def patternAvg (D : StepBand X) (f : Fin k → ℕ → ℕ → ℝ) (n : ℕ) :=
  D.avg n (fun j q => ∏ i, f i n (j+i.val*q))

namespace RemoteBias
variable (B : RemoteBias S)
include B

theorem replace_one (D : StepBand X) {d : ℕ} (a : Fin (d+1))
    (f h : Fin (d+1) → ℕ → ℕ → ℝ)
    (hf : ∀ i n j, |f i n j| ≤ 1) (eq : ∀ i, i ≠ a → f i = h i)
    (c : ℝ) (diff : ∀ n j, f a n j - h a n j = c * B.R n j) :
    Tendsto (fun n => patternAvg D f n - patternAvg D h n) atTop (𝓝 0) := by
  have hn (i : Fin d) : (a.succAbove i).val ≠ a.val :=
    fun e => Fin.succAbove_ne a i (Fin.ext e)
  have ht := (B.at_site D a.val (fun i => (a.succAbove i).val) hn
    (fun i => f (a.succAbove i)) (fun i => hf _)).const_mul c
  rw [mul_zero] at ht
  apply ht.congr
  intro n
  unfold patternAvg
  rw [← D.scale,← D.sub]
  congr 1
  funext j q
  rw [Fin.prod_univ_succAbove (fun i => f i n (j+i.val*q)) a,
    Fin.prod_univ_succAbove (fun i => h i n (j+i.val*q)) a]
  simp only [← fun i => eq _ (Fin.succAbove_ne a i),← sub_mul,diff,mul_assoc]

theorem replace_all (D : StepBand X) (f h : Fin k → ℕ → ℕ → ℝ)
    (hf : ∀ i n j, |f i n j| ≤ 1) (hh : ∀ i n j, |h i n j| ≤ 1)
    (c : Fin k → ℝ) (diff : ∀ i n j, f i n j - h i n j = c i * B.R n j) :
    Tendsto (fun n => patternAvg D f n - patternAvg D h n) atTop (𝓝 0) := by
  cases k with
  | zero =>
    have he : f = h := funext fun i => Fin.elim0 i
    simp [he]
  | succ k =>
    let u := fun (s : Finset (Fin (k+1))) i => if i ∈ s then f i else h i
    have step (s : Finset (Fin (k+1))) :
        Tendsto (fun n => patternAvg D (u s) n - patternAvg D h n) atTop (𝓝 0) := by
      induction s using Finset.induction_on with
      | empty => simp [u]
      | @insert a s ha ih =>
        have hb (i n j) : |u (insert a s) i n j| ≤ 1 := by
          unfold u
          split <;> first | exact hf _ _ _ | exact hh _ _ _
        have he (i) (hi : i ≠ a) : u (insert a s) i = u s i := by simp [u,hi]
        have hd (n j) : u (insert a s) a n j - u s a n j = c a * B.R n j := by
          simpa [u,ha] using diff a n j
        simpa only [sub_add_sub_cancel,add_zero] using
          (B.replace_one D a _ _ hb he _ hd).add ih
    simpa [u] using step univ

end RemoteBias

def matchProb (b : Bit) (p : ℝ) := if b = 0 then p else 1-p

theorem match_unit (b : Bit) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) :
    matchProb b p ∈ Set.Icc (0:ℝ) 1 := by
  unfold matchProb
  split
  · exact hp
  · exact ⟨by linarith [hp.2],by linarith [hp.1]⟩

theorem match_actual (b : Bit) {j : ℕ} (hj : 0 < j) :
    matchProb b (plus j) = if bit (j-1) = b then 1 else 0 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_comm 1 i]
  simp only [matchProb,plus,sign_bit,Nat.add_sub_cancel]
  generalize bit i = u
  fin_cases u <;> fin_cases b <;> norm_num

def pairAvg (D : StepBand X) (w : Fin k → Bit) (a : ℕ → ℕ → ℝ) (n : ℕ) :=
  D.avg n (fun j q => pairTest (fun i => matchProb (w i) (a n (j+i.val*q))))

namespace RemoteBias
variable (B : RemoteBias S)

theorem pair_replace (D : StepBand X) (w : Fin k → Bit) :
    Tendsto (fun n => pairAvg D w (fun _ => plus) n - pairAvg D w B.A n)
      atTop (𝓝 0) := by
  let f := fun (i : Fin k) (_ j : ℕ) => matchProb (w i) (plus j)
  let h := fun (i : Fin k) (n j : ℕ) => matchProb (w i) (B.A n j)
  let c := fun i => if w i = 0 then (1:ℝ) else -1
  have hf (i n j) : f i n j ∈ Set.Icc (0:ℝ) 1 :=
    match_unit _ (by unfold plus; split <;> norm_num)
  have hh (i n j) : h i n j ∈ Set.Icc (0:ℝ) 1 := match_unit _ (B.unit _ _)
  have hd (i n j) : f i n j - h i n j = c i * B.R n j := by
    unfold f h c matchProb R
    split <;> ring
  have h1 := B.replace_all D f h
    (fun i n j => (abs_of_nonneg (hf i n j).1).trans_le (hf i n j).2)
    (fun i n j => (abs_of_nonneg (hh i n j).1).trans_le (hh i n j).2) c hd
  have h2 := B.replace_all D (fun i n j => 1-f i n j) (fun i n j => 1-h i n j)
    (fun i n j => abs_le.mpr ⟨by linarith [(hf i n j).2],by linarith [(hf i n j).1]⟩)
    (fun i n j => abs_le.mpr ⟨by linarith [(hh i n j).2],by linarith [(hh i n j).1]⟩)
    (fun i => -c i) (fun i n j => by linarith [hd i n j])
  have ht := h1.add h2
  rw [add_zero] at ht
  apply ht.congr
  intro n
  simp only [pairAvg,pairTest,D.add,patternAvg,f,h]
  ring

end RemoteBias
end
end Liouville.Residues
