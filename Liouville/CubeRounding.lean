import Liouville.CubeInterior
namespace Liouville.Interval
open Finset
noncomputable section
variable {d L T p : ℕ}

abbrev Digits (d p : ℕ) := Fin p × (Fin d → Fin p)

def remDigit (hp : 0 < p) (x : ℤ) : Fin p :=
  ⟨(x % p).toNat,by have := Int.emod_lt_of_pos x (by omega : (0:ℤ) < p); omega⟩

theorem digit_cast (hp : 0 < p) (x : ℤ) : ((remDigit hp x).val:ℤ) = x % p :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

theorem digit_bound (u : Digits d p) (A : Vertex d) :
    0 ≤ linearTerm A u.1.val (fun i => (u.2 i).val) ∧
    linearTerm A u.1.val (fun i => (u.2 i).val) ≤ ((d:ℤ)+1)*p := by
  unfold linearTerm
  refine ⟨add_nonneg (by positivity) (sum_nonneg fun i _ => Int.natCast_nonneg _),?_⟩
  have hs : (∑ i ∈ A, ((u.2 i).val:ℤ)) ≤ (d:ℤ)*p := by
    apply (sum_le_sum (g := fun _ => (p:ℤ)) (fun i _ => Int.ofNat_le.mpr (u.2 i).isLt.le)).trans
    rw [sum_const,nsmul_eq_mul]
    have ha : A.card ≤ d := by simpa using card_le_univ A
    gcongr
  rw [add_mul,one_mul]
  have := u.1.isLt
  linarith

theorem div_identity (hp : 0 < p) (b : Box d T) (A : Vertex d) :
    point b.val.1 b.val.2 A =
      (p:ℤ) * (linearTerm A ((b.val.1.val:ℤ)/p-1) (fun i => (b.val.2 i).val/p)+1) +
      linearTerm A (remDigit hp b.val.1.val).val (fun i => (remDigit hp (b.val.2 i).val).val) := by
  simp only [linearTerm,digit_cast,sub_add_eq_add_sub,add_sub_cancel_right,Finset.mul_sum,mul_add]
  rw [add_add_add_comm,← sum_add_distrib]
  simp only [Int.mul_ediv_add_emod,point]

theorem div_interior (hp : 0 < p) (ht : T ≤ p*L+p) (d : ℕ) :
    (interior d T ((d+2)*p)).card ≤ Fintype.card (Box d L)*p^(d+1) := by
  let S := interior d T ((d+2)*p)
  let D : S → Digits d p := fun b =>
    (remDigit hp b.val.val.1.val,fun i => remDigit hp (b.val.val.2 i).val)
  have hv (b : S) (A : Vertex d) :
      let t := linearTerm A ((b.val.val.1.val:ℤ)/p-1) (fun i => (b.val.val.2 i).val/p)
      0 ≤ t ∧ t < L := by
    have hh := interior_lower b A
    have hu := (b.val.property A).2
    have hi := div_identity hp b.val A
    have hd := digit_bound (D b) A
    dsimp only [D] at hd
    have ht' : (T:ℤ) ≤ (p:ℤ)*L+p := by exact_mod_cast ht
    push_cast at hh
    dsimp only
    constructor
    · apply nonneg_of_mul_nonneg_right _ (by omega : (0:ℤ) < p)
      linarith
    apply lt_of_mul_lt_mul_left _ (by omega : (0:ℤ) ≤ p)
    linarith
  let e : S → Box d L × Digits d p := fun b => (packBox _ _ (hv b),D b)
  have he : Function.Injective e := by
    intro b c h
    obtain ⟨ha,hb⟩ := Prod.mk.inj h
    obtain ⟨h1,h2⟩ := pack_inj ha
    have same (x y : ℤ) (hq : x/p = y/p) (hr : remDigit hp x = remDigit hp y) : x = y := by
      have hm := congrArg (fun t : Fin p => (t.val:ℤ)) hr
      dsimp only at hm
      rw [digit_cast,digit_cast] at hm
      exact (Int.mul_ediv_add_emod x p).symm.trans (by rw [hq,hm,Int.mul_ediv_add_emod])
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · exact Fin.ext (Int.ofNat_inj.mp (same _ _ (sub_left_inj.mp h1) (Prod.mk.inj hb).1))
    funext i
    exact Subtype.ext (same _ _ (congrFun h2 i) (congrFun (Prod.mk.inj hb).2 i))
  simpa [S,Digits,Fintype.card_fun,pow_succ',mul_assoc] using Fintype.card_le_of_injective e he

theorem mul_interior (hp : 0 < p) (ht : p*L ≤ T+p) (d : ℕ) :
    (interior d L (d+2)).card * p^(d+1) ≤ Fintype.card (Box d T) := by
  let S := interior d L (d+2)
  let X := fun b : S × Digits d p => (p:ℤ)*(b.1.val.val.1.val-(d+2:ℤ)) + b.2.1.val
  let H := fun (b : S × Digits d p) (i : Fin d) => (p:ℤ)*(b.1.val.val.2 i).val + (b.2.2 i).val
  have hv (b : S × Digits d p) (A : Vertex d) :
      0 ≤ linearTerm A (X b) (H b) ∧ linearTerm A (X b) (H b) < T := by
    have hh := interior_lower b.1 A
    have hu := (b.1.val.property A).2
    have hd := digit_bound b.2 A
    have ht' : (p:ℤ)*L ≤ T+(p:ℤ) := by exact_mod_cast ht
    push_cast at hh
    have he : linearTerm A (X b) (H b) =
        p*(point b.1.val.val.1 b.1.val.val.2 A - (d+2:ℤ)) +
        linearTerm A b.2.1.val (fun i => (b.2.2 i).val) := by
      unfold linearTerm X H point
      rw [sum_add_distrib,← mul_sum]
      ring
    rw [he]
    refine ⟨add_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hh)) hd.1,?_⟩
    linarith [mul_lt_mul_of_pos_left hu (by omega : (0:ℤ) < p)]
  let e : S × Digits d p → Box d T := fun b => packBox _ _ (hv b)
  have he : Function.Injective e := by
    intro b c h
    obtain ⟨h1,h2⟩ := pack_inj h
    have same (x y : ℤ) (i j : Fin p) (hh : p*x+i.val = p*y+j.val) :
        x = y ∧ i = j := by
      have hi : (i.val:ℤ) / p = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
      have hj : (j.val:ℤ) / p = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
      have hq := congrArg (fun t : ℤ => t / p) hh
      simp only [Int.mul_add_ediv_left _ _ (by omega : (p:ℤ) ≠ 0),hi,hj,add_zero] at hq
      exact ⟨hq,Fin.ext (by rw [hq] at hh; omega)⟩
    have hz := same _ _ _ _ h1
    have hs (i : Fin d) := same _ _ _ _ (congrFun h2 i)
    exact Prod.ext (Subtype.ext (Subtype.ext (Prod.ext
      (Fin.ext (Int.ofNat_inj.mp (sub_left_inj.mp hz.1))) (funext fun i => Subtype.ext (hs i).1))))
      (Prod.ext hz.2 (funext fun i => (hs i).2))
  simpa [S,Digits,Fintype.card_fun,pow_succ',mul_assoc] using Fintype.card_le_of_injective e he

end
end Liouville.Interval
