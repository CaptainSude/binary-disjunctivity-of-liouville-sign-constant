import Liouville.ReturnEdge
namespace Liouville.Sliding
open Residues Finset OrbitPredictor
noncomputable section
variable {x T B : ℕ} {e : ℝ} {F g : ℕ → ℝ} {O : OrbitClass}

def avg (B : ℕ) (f : ℕ → ℝ) (n : ℕ) := (∑ i : Fin B, f (n+i.val)) / B

def Majorant (O : OrbitClass) (B : ℕ) (F : ℕ → ℝ) :=
  ∀ n, ∀ f ∈ O.family, |(∑ i : Fin B, sign (n+i.val)*f i.val) / (B:ℝ)| ≤ F n

theorem point (hg : O.onTiles T g) (hu : ∀ t, |g t| ≤ 1)
    (hb : 0 < B) (hp : ∀ n, 0 ≤ F n) (h : Majorant O B F) (n : ℕ) :
    |avg B (fun t => sign t*g t) n| ≤ F n + edge T B n := by
  unfold edge avg
  split
  next =>
    apply le_add_of_nonneg_of_le (hp n)
    rw [abs_div,abs_of_pos (by positivity : 0 < (B:ℝ)),div_le_iff₀ (by positivity : 0 < (B:ℝ))]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa [abs_mul,sign_abs] using sum_le_sum (s := univ) (fun (i : Fin B) _ => hu (n+i.val))
  next he =>
    obtain ⟨f,hf,hg'⟩ := hg (n/T)
    have eq (i : Fin B) : g (n+i.val) = f (n%T+i.val) := by
      rw [← hg' _ (by omega)]
      congr 1
      rw [← Nat.add_assoc,Nat.div_add_mod']
    simp_rw [eq]
    rw [add_zero]
    simpa using h n _ (O.progression _ hf (n%T) 1 (by decide))

theorem sliding_score (hx : 2 ≤ x) (ht : 0 < T) (he : 0 < e)
    (hb : 0 < B) (hbt : B ≤ T) (hbe : (B:ℝ) ≤ T*e)
    (hs : 1/((x:ℝ)+1)*T ≤ mass x (x^2)*e)
    (hp : ∀ n, 0 ≤ F n) (h : Majorant O B F) (hd : Dyadic x F e)
    (hg : O.onTiles T g) (hu : ∀ t, |g t| ≤ 1) :
    score x sign g ≤ 8*e := by
  let f := fun t => sign t*g t
  have hf (t) : |f t| ≤ 1 := by simpa [f,abs_mul,sign_abs] using hu t
  have hm : 0 < mass x (x^2) := by linarith [harm_lower hx]
  have ha : |meanOn x (avg B f) - meanOn x f| ≤ 2*e := by
    unfold meanOn
    rw [← sub_div,abs_div,abs_of_pos hm,div_le_iff₀ hm]
    apply average_error hb f (fun i t => f (t+i.val))
    intro i
    refine (shift_bound f hf _ _ i.val).trans ?_
    have hi : ((2*i.val:ℕ):ℝ) ≤ 2*T := by exact_mod_cast Nat.mul_le_mul_left 2 (i.isLt.le.trans hbt)
    nlinarith [mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 1/((x:ℝ)+1))]
  have hl := (mean_abs hm (avg B f)).trans (mean_mono hm
    (g := fun t => F t + edge T B t) (fun t _ => point hg hu hb hp h t))
  rw [mean_add] at hl
  change |meanOn x f| ≤ 8*e
  linarith [dyadic_mean hx he.le hp hd,edge_mean hx ht he.le hbe hs,
    abs_sub_abs_le_abs_sub (meanOn x f) (meanOn x (avg B f)),abs_sub_comm (meanOn x f) (meanOn x (avg B f))]

end
end Liouville.Sliding
