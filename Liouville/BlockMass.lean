import Liouville.BlockOrbits
namespace Liouville.Interval
open Fit Finset
noncomputable section
variable {d k K H p N : ℕ} {O P : OrbitClass} {C : ℝ} {V : Row}

theorem segments_bound (hv : segments O C V) (hc : 0 ≤ C) (m : ℕ) : |V m| ≤ C := by
  rcases hv with rfl|⟨l,t,e,_,a,ha,b,hb,c,hc',h⟩
  · simpa using hc
  rw [h]
  split
  · rw [abs_mul]
    apply le_trans _ hc'
    apply mul_le_of_le_one_right (abs_nonneg _)
    split
    · exact O.bounded _ ha _
    exact O.bounded _ hb _
  simpa using hc

theorem local_bound {U : Vertex d → Row}
    (hu : ∀ A, segments O C (U A) ∨ segments P C (U A)) (hc : 0 ≤ C)
    (b : BlockPoint (d+1) K) (n : BlockPoint (d+1) H) :
    |localProduct N U b n| ≤ C^(2^d) := by
  unfold localProduct
  split
  · rw [Finset.abs_prod]
    apply (prod_le_prod (g := fun _ => C) (fun _ _ => abs_nonneg _) ?_).trans_eq
    · simp [Vertex]
    intro A _
    exact (hu A).elim (fun h => segments_bound h hc _) (fun h => segments_bound h hc _)
  rw [abs_zero]
  positivity

def hits (H : ℕ) (t : BlockPoint k p) :=
  univ.filter fun n : BlockPoint k H => ∀ i, (n i).val % p = (t i).val

theorem hits_bound (hp : p ≤ H) (t : BlockPoint k p) :
    (hits H t).card * p^k ≤ (2*H)^k := by
  let e : hits H t → BlockPoint k (H/p+1) := fun n i =>
    ⟨(n.val i).val/p,Nat.lt_succ_of_le (Nat.div_le_div_right (n.val i).isLt.le)⟩
  have he : Function.Injective e := by
    intro n m h
    apply Subtype.ext
    funext i
    exact Fin.ext (same_quotient (((mem_filter.mp n.property).2 i).trans
      ((mem_filter.mp m.property).2 i).symm) (congrArg Fin.val (congrFun h i)))
  have hn : (hits H t).card ≤ (H/p+1)^k := by
    simpa [BlockPoint,Fintype.card_fun] using Fintype.card_le_of_injective e he
  apply (Nat.mul_le_mul_right _ hn).trans
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by rw [add_mul,one_mul]; have := Nat.div_mul_le_self H p; omega) _

theorem box_split (t : BlockPoint k p) (G : BlockPoint k H → ℝ) :
    boxError t G = (p:ℝ)^k * (∑ n ∈ hits H t, G n) - ∑ n, G n := by
  simp only [boxError,sub_mul,one_mul,sum_sub_distrib,ite_mul,zero_mul,← sum_filter,← mul_sum,hits]

theorem box_mass (hp : p ≤ H) (t : BlockPoint k p) (G : BlockPoint k H → ℝ)
    (hc : 0 ≤ C) (hg : ∀ n, |G n| ≤ C) :
    |boxError t G| ≤ ((2:ℝ)^k+1)*C*(H:ℝ)^k := by
  have h (S : Finset (BlockPoint k H)) : |∑ n ∈ S, G n| ≤ S.card*C := by
    apply (abs_sum_le_sum_abs _ _).trans
    simpa only [nsmul_eq_mul] using sum_le_card_nsmul S _ _ (fun n _ => hg n)
  have h1 := h univ
  simp only [card_univ,BlockPoint,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow] at h1
  have h2 : ((hits H t).card:ℝ)*p^k ≤ (2*(H:ℝ))^k := by exact_mod_cast hits_bound hp t
  rw [box_split]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (p:ℝ)^k)]
  apply (add_le_add (mul_le_mul_of_nonneg_left (h (hits H t)) (by positivity : 0 ≤ (p:ℝ)^k)) h1).trans
  rw [mul_pow] at h2
  linarith only [mul_le_mul_of_nonneg_right h2 hc]

end
end Liouville.Interval
