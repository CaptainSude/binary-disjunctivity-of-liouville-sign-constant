import Liouville.DivideWindow
namespace Liouville.Residues
open Finset Filter Topology
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {p : I → ℕ}

omit [DecidableEq I] in
theorem indicator_eq (p : I → ℕ) (j n : ℕ) :
    indicator p j n = if (univ.filter (fun i => p i ∣ n)).card = j then 1 else 0 := by
  unfold indicator event flag
  congr 1
  congr 2
  ext
  simp

theorem indicator_insert (hc : ∀ i k, i ≠ k → Nat.Coprime (p i) (p k))
    (i : I) (j n : ℕ) (hn : ¬p i ∣ n) :
    indicator p (j+1) (p i*n) = indicator p j n := by
  classical
  have he : (univ.filter fun k => p k ∣ p i*n) =
      insert i (univ.filter fun k => p k ∣ n) := by
    ext k
    simp only [mem_filter,mem_univ,true_and,mem_insert]
    by_cases h : k = i
    · simp [h]
    rw [or_iff_right h]
    exact ⟨(hc k i h).dvd_of_dvd_mul_left,fun hd => dvd_mul_of_dvd_right hd _⟩
  have hni : i ∉ univ.filter (fun k => p k ∣ n) := by simp [hn]
  rw [indicator_eq,indicator_eq,he,card_insert_of_notMem hni]
  simp

theorem multiple_fraction {x q : ℕ} (hx : 2 ≤ x) (hq : 0 < q) :
    meanOn x (fun t => if q ∣ t then 1 else 0) ≤ 1/(q:ℝ) + 2/mass x (x^2) := by
  have hm : 0 < mass x (x^2) := by linarith [harm_lower hx]
  have h := (abs_le.mp (lift_error hx hq (f := fun _ => 1) (by simp))).2
  rw [mean_const hm] at h
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  apply le_of_mul_le_mul_left _ hq'
  rw [mul_add,mul_one_div,div_self hq'.ne',← mul_div_assoc,mul_comm (q:ℝ) 2]
  exact sub_le_iff_le_add'.mp h

omit [DecidableEq I] in
theorem indicator_unit (p : I → ℕ) (j n : ℕ) : indicator p j n ∈ Set.Icc (0:ℝ) 1 := by
  unfold indicator event flag
  split <;> simp

def oneTerm (p : I → ℕ) (i : I) (j : ℕ) (f : ℕ → ℝ) (n : ℕ) :=
  liftDiv (p i) f n * indicator p (j+1) n

theorem term_error {x : ℕ} (hx : 2 ≤ x) (hp : ∀ i, 0 < p i)
    (hc : ∀ i k, i ≠ k → Nat.Coprime (p i) (p k))
    (i : I) (j : ℕ) {f : ℕ → ℝ} (hf : ∀ n, |f n| ≤ 1) :
    |(p i:ℝ)*meanOn x (oneTerm p i j f) - meanOn x (fun t => f t * indicator p j t)| ≤
      2*p i / mass x (x^2) + (1/(p i:ℝ) + 2/mass x (x^2)) := by
  let g := fun n => f n * indicator p (j+1) (p i*n)
  let v := fun n => f n * indicator p j n
  have hg (n : ℕ) : |g n| ≤ 1 := by
    rw [show g n = _ from rfl,abs_mul,abs_of_nonneg (indicator_unit _ _ _).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (indicator_unit _ _ _).2).trans (hf n)
  have he : oneTerm p i j f = liftDiv (p i) g := by
    funext n
    unfold oneTerm liftDiv g
    split
    · rename_i hd
      rw [Nat.mul_div_cancel' hd]
    · simp
  rw [he]
  apply (abs_sub_le _ (meanOn x g) _).trans
  apply add_le_add (lift_error hx (hp i) hg)
  change |meanOn x g - meanOn x v| ≤ _
  rw [← mean_sub]
  have hm : 0 < mass x (x^2) := by linarith [harm_lower hx]
  apply (mean_abs hm _).trans
  apply le_trans _ (multiple_fraction hx (hp i))
  apply mean_mono hm
  intro t _
  unfold g v
  by_cases ht : p i ∣ t
  · rw [if_pos ht,← mul_sub,abs_mul]
    apply (mul_le_of_le_one_left (abs_nonneg _) (hf t)).trans
    have h1 := indicator_unit p (j+1) (p i*t)
    have h2 := indicator_unit p j t
    exact abs_le.mpr (by constructor <;> linarith [h1.1,h1.2,h2.1,h2.2])
  · rw [if_neg ht,indicator_insert hc i j t ht,sub_self,abs_zero]

end
end Liouville.Residues
