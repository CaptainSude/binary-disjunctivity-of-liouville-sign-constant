import Liouville.ForecastCode
namespace Liouville
open Filter Topology Residues Residues.Cyclic
noncomputable section

def LowRate (X : ℕ → ℕ) (D : Marks) := ∀ ε : ℝ, 0 < ε →
  ∀ᶠ B in atTop, ∀ᶠ n in atTop, entropy (X n) (X n^2) (labels (D n) B) ≤ B*ε

namespace WindowCore
variable {k : ℕ} {w : Fin k → Bit} (A : WindowCore w)

theorem agree_word (n B : ℕ) : labels (A.exactTape n) B =
    fun j => agree (labels (A.frozen.tape n) B j) (labels (A.Q n) B j) := by
  funext j i
  change keepLabel (A.Q n (j+i.val)) (A.frozen.tape n (j+i.val)) = _
  simp only [keepLabel,agree,labels]
  split_ifs <;> grind

theorem label_rate (pnt : PrimeAsymptotics) (hk : 0 < k)
    (hs : ShortLists A.family.allowed) (h0 : A.zeroEntropy) :
    LowRate A.X A.exactTape := by
  intro ε he
  let d := A.family.depth
  let t := min 1 (ε/16)
  have ht : 0 < t := lt_min (by norm_num) (by positivity)
  have hu : t ≤ 1 := min_le_left _ _
  have hn : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht.le hu)
  let e := ε/8/(((d:ℝ)+2)*(1+(-Real.log t)))
  let z := ε/8/((d:ℝ)+1)
  have hp : 0 < e := by unfold e; positivity
  have hz : 0 < z := by unfold z; positivity
  have hcost : ((d:ℝ)+2)*e*(-Real.log t) ≤ ε/8 := by
    have eq : e*(((d:ℝ)+2)*(1+(-Real.log t))) = ε/8 := by
      unfold e
      exact div_mul_cancel₀ _ (by positivity)
    linarith [mul_nonneg (by positivity : 0 ≤ (d:ℝ)+2) hp.le]
  have hsize : d*z ≤ ε/8 := by
    have eq : z*((d:ℝ)+1) = ε/8 := div_mul_cancel₀ _ (by positivity)
    linarith
  let C := Real.log 2 + ((2^d:ℕ):ℝ)*Real.log 3
  have hC : ∀ᶠ B : ℕ in atTop, C ≤ (B:ℝ)*(ε/4) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (C/(ε/4)))] with B h
    exact (div_le_iff₀ (by positivity)).mp h
  filter_upwards [A.forecast_code pnt hk hs hp hz,h0 (ε/4) (by positivity),hC]
    with B hbook hrem hconst
  obtain ⟨D,hD,herr⟩ := hbook
  have hlist : Real.log 2 + Real.log (Fintype.card (D.Code d)) ≤ B*(ε/4+ε/8) := by
    rw [D.size_log]
    unfold C at hconst
    linarith [mul_le_mul_of_nonneg_left hD (Nat.cast_nonneg (α := ℝ) d),
      mul_le_mul_of_nonneg_left hsize (Nat.cast_nonneg (α := ℝ) B)]
  filter_upwards [A.grows.eventually (eventually_ge_atTop 2),hrem,herr] with n hx hr ha
  have hm : 0 < mass (A.X n) (A.X n^2) := by linarith [harm_lower hx]
  let X := A.X n
  let u := labels (A.frozen.tape n) B
  let v := labels (A.Q n) B
  have h := agreement_entropy hm u v (fun j => D.best d (v j)) D.decode ht hu
  rw [A.agree_word]
  apply le_of_mul_le_mul_left _ hm
  apply h.trans
  have hb : entropy X (X^2) u + Real.log 2 + Real.log (Fintype.card (D.Code d)) +
      B * (2*t) + B*(((d:ℝ)+2)*e)*(-Real.log t) ≤ B*ε := by
    change entropy X (X^2) u ≤ _ at hr
    have hl := Nat.cast_nonneg (α := ℝ) B
    linarith [mul_nonneg hl he.le,mul_le_mul_of_nonneg_left hcost hl,
      mul_le_mul_of_nonneg_left (show t ≤ ε/16 from min_le_right _ _) hl]
  have hw := mul_le_mul_of_nonneg_right ha hn
  change weightedSum X (X^2) (fun j => mistakes (D.decode (D.best d (v j))) (v j)) *
    (-Real.log t) ≤ mass X (X^2)*(B*((d+2:ℝ)*e))*(-Real.log t) at hw
  change 0 < mass X (X^2) at hm
  exact (add_le_add le_rfl hw).trans (by
    unfold X at *
    linarith only [mul_le_mul_of_nonneg_left hb hm.le])

end WindowCore
end
end Liouville
