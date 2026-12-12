import Liouville.TileEdge
namespace Liouville.Residues.Cyclic
open Finset
noncomputable section
variable {T x : ℕ} {f : ℕ → ℝ} {δ : ℝ}

theorem upper_weight (w : ℕ → ℝ) (hw : Antitone w) (hn : ∀ i, 0 ≤ w i)
    (h : ∀ n, (∑ i ∈ range n, f i) ≤ T) (n : ℕ) :
    ∑ i ∈ range n, w i * f i ≤ w 0 * T := by
  have eq := sum_range_by_parts w f n
  simp only [smul_eq_mul] at eq
  rw [eq]
  have ht := mul_le_mul_of_nonneg_left (h n) (hn (n-1))
  have hs := sum_le_sum (s := range (n-1)) (fun i _ =>
    mul_le_mul_of_nonpos_left (h (i+1)) (sub_nonpos.mpr (hw (Nat.le_succ i))))
  rw [← sum_mul,sum_range_sub] at hs
  exact (sub_le_sub ht hs).trans_eq (by ring)

theorem tile_prefix (ht : 0 < T) (hf : ∀ i, f i ≤ 1)
    (h : ∀ j, ∑ i ∈ range T, f (T*j+i) ≤ 0) (n : ℕ) :
    ∑ i ∈ range n, f i ≤ T := by
  have hb (m : ℕ) : ∑ i ∈ range (T*m), f i ≤ 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ,sum_range_add]
      exact add_nonpos ih (h m)
  have hr : ∑ i ∈ range (n%T), f (T*(n/T)+i) ≤ T := by
    refine (sum_le_sum (s := range (n%T)) (fun i _ => hf (T*(n/T)+i))).trans ?_
    simpa using (Nat.cast_le (α := ℝ)).mpr (Nat.mod_lt n ht).le
  have hh := add_le_add (hb (n/T)) hr
  rwa [← sum_range_add,Nat.div_add_mod,zero_add] at hh

theorem tile_harmonic (hx : 2 ≤ x) (ht : 0 < T) (hd : 0 ≤ δ)
    (hf : ∀ i, f i ≤ 1)
    (h : ∀ j, ∑ i ∈ range T, f (x+1+T*j+i) ≤ T*δ)
    {η : ℝ} (hs : 1/((x:ℝ)+1)*T ≤ mass x (x^2)*η) :
    meanOn x f ≤ δ+η := by
  let w (i : ℕ) := 1/(((x+i:ℕ):ℝ)+1)
  let g (i : ℕ) := f (x+1+i)-δ
  have hw : Antitone w := by
    intro a b hab
    exact one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right (Nat.add_le_add_left hab x) 1)
  have h0 (i : ℕ) : g i ≤ 1 := (sub_le_self _ hd).trans (hf _)
  have h1 (j : ℕ) : ∑ i ∈ range T, g (T*j+i) ≤ 0 := by
    simp only [g,← Nat.add_assoc,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    exact sub_nonpos.mpr (h j)
  have hh := (upper_weight w hw (fun i => by unfold w; positivity)
    (tile_prefix ht h0 h1) (x^2-x)).trans hs
  have hm : 0 < mass x (x^2) := by linarith [harm_lower hx]
  have he : meanOn x (fun j => f j-δ) ≤ η := by
    unfold meanOn weightedSum
    rw [div_le_iff₀ hm,sum_Ico_eq_sum_range,mul_comm η]
    simpa only [w,g,← Nat.add_assoc,Nat.add_right_comm x 1] using hh
  rw [mean_sub,mean_const hm] at he
  linarith

end
end Liouville.Residues.Cyclic
