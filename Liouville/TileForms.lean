import Liouville.IntervalNorm
namespace Liouville.Residues.Cyclic
open Finset
noncomputable section
variable {N k : ℕ} [NeZero N]

omit [NeZero N] in
theorem site_unit (hp : N.Prime) (hn : k ≤ N) {i a : Fin k} (hi : i ≠ a) :
    IsUnit ((i.val:ZMod N) - a.val) := by
  have aux (u v : Fin k) (h : v.val < u.val) : IsUnit ((u.val:ZMod N)-v.val) := by
    rw [← Nat.cast_sub h.le,ZMod.isUnit_iff_coprime,Nat.coprime_comm,hp.coprime_iff_not_dvd]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  rcases lt_or_gt_of_ne (show i.val ≠ a.val from fun e => hi (Fin.ext e)) with h|h
  · simpa using (aux a i h).neg
  exact aux i a h

def progression (d : ZMod N → ℝ) (b : Fin k → ZMod N → ℝ) :=
  avg (fun q => avg (fun x => d q * ∏ i, b i (x + (i.val:ZMod N)*q)))

theorem one_site (hp : N.Prime) (hn : k ≤ N) (a : Fin k)
    (d : ZMod N → ℝ) (hd : ∀ q, |d q| ≤ 1)
    (b c : Fin k → ZMod N → ℝ) (hb : ∀ i x, |b i x| ≤ 1)
    (he : ∀ i, i ≠ a → b i = c i) :
    (progression d b - progression d c)^(2^k) ≤ cube k (fun x => b a x - c a x) := by
  let t (i : Fin k) := (i.val:ZMod N) - a.val
  let v (i : Fin k) := if i = a then (0:ZMod N) else (t i)⁻¹
  let B (i : Fin k) := if i = a then d else fun z => b i (t i*z)
  let f (x : ZMod N) := b a x - c a x
  have hB (i : Fin k) (z) : |B i z| ≤ 1 := by
    unfold B
    split
    · exact hd z
    exact hb _ _
  have key (q x : ZMod N) :
      d q * (∏ i, b i ((x-a.val*q)+i.val*q)) -
      d q * (∏ i, c i ((x-a.val*q)+i.val*q)) =
      f x * ∏ i, B i (q+v i*x) := by
    have e (i : Fin k) (hi : i ≠ a) :
        B i (q+v i*x) = b i ((x-a.val*q)+i.val*q) := by
      simp only [B,v,if_neg hi,mul_add,← mul_assoc]
      rw [ZMod.mul_inv_of_unit (t i) (site_unit hp hn hi),one_mul]
      unfold t
      congr 1
      ring
    rw [← mul_prod_erase _ _ (mem_univ a),← mul_prod_erase univ
      (fun i => c i ((x-a.val*q)+i.val*q)) (mem_univ a),
      ← mul_prod_erase univ (fun i => B i (q+v i*x)) (mem_univ a)]
    have eq1 : (∏ i ∈ univ.erase a, B i (q+v i*x)) =
        ∏ i ∈ univ.erase a, b i ((x-a.val*q)+i.val*q) :=
      prod_congr rfl fun i hi => e i (mem_erase.mp hi).1
    have eq2 : (∏ i ∈ univ.erase a, c i ((x-a.val*q)+i.val*q)) =
        ∏ i ∈ univ.erase a, b i ((x-a.val*q)+i.val*q) := by
      apply prod_congr rfl
      intro i hi
      rw [he i (mem_erase.mp hi).1]
    rw [eq1,eq2]
    simp only [sub_add_cancel,B,if_pos rfl,v,zero_mul,add_zero,f]
    ring
  have eq : progression d b - progression d c = forms univ v B f := by
    unfold progression forms
    have sub (g h : ZMod N → ℝ) : avg g - avg h = avg (fun z => g z - h z) :=
      ((uniform _).E.map_sub g h).symm
    rw [sub]
    congr 1
    funext q
    rw [sub,← translate (-(a.val*q))]
    simp only [← sub_eq_add_neg,key]
  rw [eq]
  simpa only [card_univ,Fintype.card_fin] using von_neumann univ v B hB f

theorem all_sites (hp : N.Prime) (hn : k ≤ N) (hk : 0 < k)
    (d : ZMod N → ℝ) (hd : ∀ q, |d q| ≤ 1)
    (b c : Fin k → ZMod N → ℝ) (hb : ∀ i x, |b i x| ≤ 1) (hc : ∀ i x, |c i x| ≤ 1)
    {δ : ℝ} (hδ : 0 ≤ δ) (hu : ∀ i, cube k (fun x => b i x - c i x) ≤ δ^(2^k)) :
    |progression d b - progression d c| ≤ k*δ := by
  let u := fun (s : Finset (Fin k)) i => if i ∈ s then b i else c i
  have step (s : Finset (Fin k)) :
      |progression d (u s) - progression d c| ≤ s.card*δ := by
    induction s using Finset.induction_on with
    | empty => simp [u]
    | @insert a s ha ih =>
      have hb' (i z) : |u (insert a s) i z| ≤ 1 := by
        unfold u
        split
        · exact hb _ _
        exact hc _ _
      have he (i) (hi : i ≠ a) : u (insert a s) i = u s i := by simp [u,hi]
      have h := one_site hp hn a d hd _ _ hb' he
      have e : u (insert a s) a = b a := by simp [u]
      have e' : u s a = c a := by simp [u,ha]
      rw [e,e'] at h
      have hh := h.trans (hu a)
      rw [← (Even.pow_abs (Even.pow_of_ne_zero (by decide : Even (2:ℕ)) hk.ne'))] at hh
      have hs := (pow_le_pow_iff_left₀ (abs_nonneg _) hδ (by positivity : (2:ℕ)^k ≠ 0)).mp hh
      rw [card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one]
      exact (abs_sub_le _ (progression d (u s)) _).trans ((add_le_add hs ih).trans_eq (by ring))
  simpa [u] using step univ

end
end Liouville.Residues.Cyclic
