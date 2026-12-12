import Liouville.TruthTable
namespace Liouville.Residues.Cyclic.BitBook
open Finset
noncomputable section
variable {B T d : ℕ} {e : ℝ} (D : BitBook B)

/-- Interior blocks may use different approximants. A common nonnegative
error envelope controls all overlaps. -/
def Fits (T : ℕ) (e : ℝ) (b : ℕ → Bool) : Prop :=
  ∃ v : ℕ → ℝ, (∀ j, 0 ≤ v j) ∧ (∑ i ∈ range T, v i) ≤ T*e ∧
    ∀ a < T-B, ∃ z : Fin D.size, ∀ i : Fin B, bitMiss (D.read z i) (b (a+i.val)) ≤ v (a+i.val)

theorem offsets {b : ℕ → Bool} (h : D.Fits T e b) :
    ∃ z : ℕ → Fin D.size,
      ∑ a ∈ range (T-B), ∑ i : Fin B, bitMiss (D.read (z a) i) (b (a+i.val)) ≤ B*(T*e) := by
  obtain ⟨v,hpos,hv,hz⟩ := h
  have ex (a : ℕ) : ∃ z : Fin D.size, a < T-B → ∀ i : Fin B, bitMiss (D.read z i) (b (a+i.val)) ≤ v (a+i.val) := by
    by_cases ha : a < T-B
    · obtain ⟨z,h⟩ := hz a ha
      exact ⟨z,fun _ => h⟩
    exact ⟨⟨0,D.pos⟩,fun h => (ha h).elim⟩
  choose z he using ex
  refine ⟨z,?_⟩
  rw [sum_comm]
  have h (i : Fin B) (_ : i ∈ univ) :
      ∑ a ∈ range (T-B), bitMiss (D.read (z a) i) (b (a+i.val)) ≤ T*e := by
    by_cases hT : T < B
    · have h0 : 0 ≤ T*e := le_trans (sum_nonneg fun j _ => hpos j) hv
      simpa [Nat.sub_eq_zero_of_le hT.le] using h0
    have hs : Ico i.val (i.val+(T-B)) ⊆ range T := fun j hj =>
      mem_range.mpr (by have := (mem_Ico.mp hj).2; omega)
    refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg (f := v) hs
      (fun i _ _ => hpos i)).trans hv)
    rw [sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
    apply sum_le_sum
    intro a ha
    simpa only [Nat.add_comm] using he a (mem_range.mp ha) i
  simpa using sum_le_sum h

theorem mistake_max (u v : Block B) : mistakes u v ≤ B := by
  unfold mistakes
  have h (i : Fin B) (_ : i ∈ univ) : (if u i = v i then (0:ℝ) else 1) ≤ 1 := by
    split <;> norm_num
  simpa using sum_le_sum h

def best (d : ℕ) (u : Block B) : D.Code d :=
  letI : Nonempty (D.Code d) := ⟨(fun _ => 0,fun _ => ⟨0,D.pos⟩)⟩
  (exists_min_image univ (fun z : D.Code d => mistakes (D.decode z) u) univ_nonempty).choose

def loss (d : ℕ) (u : Block B) := mistakes (D.decode (D.best d u)) u

theorem loss_le (u : Block B) (z : D.Code d) : D.loss d u ≤ mistakes (D.decode z) u := by
  letI : Nonempty (D.Code d) := ⟨(fun _ => 0,fun _ => ⟨0,D.pos⟩)⟩
  exact (exists_min_image univ (fun z : D.Code d => mistakes (D.decode z) u)
    univ_nonempty).choose_spec.2 z (mem_univ z)

theorem tile_loss (s : Tests) (fit : ∀ i : Fin d, D.Fits T e (bitAt s i))
    (F : ℕ → Block B) (tab : (Fin d → Bool) → Label)
    (hf : ∀ a < T-B, ∀ i : Fin B, F a i = tab (bits d s (a+i.val))) :
    ∑ a ∈ range T, D.loss d (F a) ≤ d*(B*(T*e)) + B*(B:ℝ) := by
  choose z hz using fun i => D.offsets (fit i)
  have h (a : ℕ) (ha : a ∈ range (T-B)) : D.loss d (F a) ≤
      ∑ t, ∑ i : Fin B, bitMiss (D.read (z t a) i) (bitAt s t (a+i.val)) := by
    apply (D.loss_le _ (tab,fun t => z t a)).trans
    rw [show F a = fun i => tab (bits d s (a+i.val)) from funext (hf a (mem_range.mp ha))]
    exact D.decode_error (tab,fun t => z t a) (fun i => bits d s (a+i.val))
  rw [← sum_range_add_sum_Ico _ (Nat.sub_le T B)]
  apply add_le_add
  · have hi := sum_le_sum h
    rw [sum_comm (s := range (T-B))] at hi
    exact hi.trans (by simpa using sum_le_sum (s := univ) fun t _ => hz t)
  · refine (sum_le_sum (fun a _ => mistake_max (D.decode (D.best d (F a))) (F a))).trans ?_
    rw [sum_const,nsmul_eq_mul,Nat.card_Ico]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : T-(T-B) ≤ B)) (by positivity)

end
end Liouville.Residues.Cyclic.BitBook
