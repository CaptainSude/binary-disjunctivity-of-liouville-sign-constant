import Liouville.TilePartition
namespace Liouville.Residues.Cyclic
open Finset
noncomputable section
variable {k T N : ℕ} {c δ : ℝ} {A : ℕ → ℝ}

def indicator (b : ℕ → Bool) (i : ℕ) : ℝ := if b i then 1 else 0
def corr (T : ℕ) (A G : ℕ → ℝ) (b : ℕ → Bool) :=
  ∑ i ∈ range T, indicator b i * (A i-G i)

theorem refine_step (T : ℕ) (A : ℕ → ℝ) (s : Tests) (b : ℕ → Bool)
    (hc : 0 < c) (h : c*T ≤ |corr T A (project T s A) b|) :
    errorSum T A (project T (b::s) A) + c^2*T ≤ errorSum T A (project T s A) := by
  let G := project T s A
  obtain ⟨t,ht,hgain⟩ : ∃ t : ℝ, t^2 = c^2 ∧ c^2*T ≤ t*corr T A G b := by
    by_cases hp : 0 ≤ corr T A G b
    · rw [abs_of_nonneg hp] at h
      exact ⟨c,rfl,by linarith [mul_le_mul_of_nonneg_left h hc.le]⟩
    · rw [abs_of_neg (lt_of_not_ge hp)] at h
      exact ⟨-c,by ring,by linarith [mul_le_mul_of_nonneg_left h hc.le]⟩
  let F := fun i => G i + t*indicator b i
  have hr : respects (b::s) F := by
    intro i j he
    simp only [key,List.map_cons,List.cons.injEq] at he
    unfold F G indicator
    rw [project_respects T s A i j he.2,he.1]
  have e (i : ℕ) (_ : i ∈ range T) :
      (A i-F i)^2 ≤ (A i-G i)^2 - 2*t*(indicator b i*(A i-G i)) + c^2 := by
    unfold F indicator
    split <;> nlinarith [sq_nonneg c]
  have hh := sum_le_sum e
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul] at hh
  have hp := project_best T A hr
  unfold errorSum at hp ⊢
  unfold corr at hgain
  unfold G at hgain hh
  linarith only [hh,hgain,hp]

variable [NeZero N]

/-- The inverse theorem is used only to supply a correlating indicator
from a prescribed class whenever the cube test fails. -/
def Inverse (k T N : ℕ) [NeZero N] (δ c : ℝ) (allowed : (ℕ → Bool) → Prop) :=
  ∀ f : ℕ → ℝ, (∀ i, |f i| ≤ 1) →
    δ^(2^k) < cube k (pad T f : ZMod N → ℝ) →
    ∃ b, allowed b ∧ c*T ≤ |∑ i ∈ range T, indicator b i * f i|

theorem regular_partition (ht : 0 < T) (hc : 0 < c)
    {allowed : (ℕ → Bool) → Prop} (inv : Inverse k T N δ c allowed)
    (ha : ∀ i, A i ∈ Set.Icc (0:ℝ) 1) {L : ℕ} (hl : 1 < L*c^2) :
    ∃ s : Tests, s.length ≤ L ∧ (∀ b ∈ s, allowed b) ∧
      cube k (pad T (fun i => project T s A i - A i) : ZMod N → ℝ) ≤ δ^(2^k) := by
  by_contra! bad
  have build (m : ℕ) (hm : m ≤ L) : ∃ s : Tests, s.length = m ∧ (∀ b ∈ s, allowed b) ∧
      errorSum T A (project T s A) + m*c^2*T ≤ T := by
    induction m with
    | zero => exact ⟨[],rfl,by simp,by simpa using project_error ha T []⟩
    | succ m ih =>
      obtain ⟨s,hs,hs',he⟩ := ih (by omega)
      have hu (i : ℕ) : |project T s A i - A i| ≤ 1 := by
        have h := project_unit ha T s i
        rw [abs_le]
        constructor <;> linarith [h.1,h.2,(ha i).1,(ha i).2]
      obtain ⟨b,hb,h⟩ := inv _ hu (bad s (by omega) hs')
      have heq : corr T A (project T s A) b =
          -(∑ i ∈ range T, indicator b i*(project T s A i-A i)) := by
        simp [corr,← sum_neg_distrib,← mul_neg]
      have step := refine_step T A s b hc (by rwa [heq,abs_neg])
      refine ⟨b::s,by simp [hs],?_,?_⟩
      · intro a ha'
        rcases List.mem_cons.mp ha' with rfl|h'
        · exact hb
        exact hs' a h'
      · rw [Nat.cast_succ]
        linarith
  obtain ⟨s,_,_,h⟩ := build L le_rfl
  have h0 : 0 ≤ errorSum T A (project T s A) := sum_nonneg fun _ _ => sq_nonneg _
  linarith [mul_lt_mul_of_pos_right hl (show 0 < (T:ℝ) by positivity)]

end
end Liouville.Residues.Cyclic
