import Liouville.Conditioning

namespace Liouville.Residues
noncomputable section
open Filter Topology

/-- Fixed-block limiting entropy and approximability of remote labels.
The radius r may depend on the tolerance but is fixed before a is chosen.
The past length p can depend on a. -/
structure RemoteApprox where
  X : ℕ → ℕ
  Y : ℕ → ℕ
  d : ℕ → ℕ → Label
  positive : ∀ᶠ n in atTop, 0 < mass (X n) (Y n)
  H : ℕ → ℝ
  near : ∀ b l, Tendsto (fun n => entropy (X n) (Y n) (history b l)) atTop (𝓝 (H l))
  past : ∀ b p l, Tendsto (fun n => entropy (X n) (Y n) (earlier b p l)) atTop (𝓝 (H p))
  approximate : ∀ e : ℝ, 0 < e → ∃ r : ℕ, ∀ a : ℕ, 0 < a →
    ∃ (p : ℕ) (f : Signs p → Block a) (g : Signs (a+2*r) → Block a),
      ∀ᶠ n in atTop, pairErrors (X n) (Y n) (labels (d n) a)
        (f ∘ earlier (a+r) p (a+2*r)) (g ∘ history (a+r) (a+2*r)) ≤ a*e

namespace RemoteApprox
variable (A : RemoteApprox)

theorem increasing (l : ℕ) : A.H l ≤ A.H (l+1) := by
  refine le_of_tendsto_of_tendsto (A.near 0 l) (A.near 0 (l+1)) ?_
  filter_upwards [A.positive] with n hn
  exact history_step hn 0 l

theorem concave : Antitone (fun l => A.H (l+1) - A.H l) := by
  apply antitone_nat_of_succ_le
  intro p
  refine le_of_tendsto_of_tendsto ((A.near 0 (p+1+1)).sub (A.past 0 (p+1) 1))
    ((A.near 0 (p+1)).sub (A.past 0 p 1)) ?_
  filter_upwards [A.positive] with n hn
  exact history_forget hn 0 p

def h := sInf (Set.range (fun l => A.H (l+1) - A.H l))

theorem step (l : ℕ) : A.H l + A.h ≤ A.H (l+1) := by
  have hb : BddBelow (Set.range (fun l => A.H (l+1) - A.H l)) := by
    refine ⟨0,?_⟩
    rintro _ ⟨j,rfl⟩
    exact sub_nonneg.mpr (A.increasing j)
  have hle : A.h ≤ A.H (l+1) - A.H l := csInf_le hb ⟨l,rfl⟩
  linarith

theorem excess (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ l : ℕ in atTop, A.H l - l*A.h ≤ l*δ := by
  obtain ⟨_,⟨k,rfl⟩,hk⟩ := exists_lt_of_csInf_lt
    (Set.range_nonempty (fun j => A.H (j+1) - A.H j))
    (show A.h < A.h + δ/2 by linarith)
  have est (l : ℕ) (hl : k ≤ l) :
      A.H l - l*(A.h + δ/2) ≤ A.H k - k*(A.h + δ/2) := by
    induction l, hl using Nat.le_induction with
    | base => exact le_rfl
    | succ l hl ih =>
      have hx : A.H (l+1) - A.H l ≤ A.H (k+1) - A.H k := A.concave hl
      rw [Nat.cast_succ]
      linarith
  obtain ⟨N,hN⟩ := exists_nat_gt ((A.H k - k*(A.h + δ/2))/(δ/2))
  filter_upwards [eventually_ge_atTop k,eventually_ge_atTop N] with l hl hn
  have he := (div_lt_iff₀ (by positivity : 0 < δ/2)).mp
    (hN.trans_le (Nat.cast_le.mpr hn))
  linarith [est l hl]

theorem information (b p l : ℕ) :
    ∀ᶠ n in atTop, sharedInfo (A.X n) (A.Y n) (earlier b p l) (history b l) ≤
      A.H l - l*A.h + 1 := by
  have ht := ((A.past b p l).add (A.near b l)).sub (A.near b (p+l))
  have hl : A.H p + A.H l - A.H (p+l) < A.H l - l*A.h + 1 := by
    linarith [profile_gap A.H A.h A.step p l]
  filter_upwards [(tendsto_order.mp ht).2 _ hl] with n hn
  rw [adjacent]
  exact hn.le

theorem tolerances {ε : ℝ} (he : 0 < ε) :
    ∃ t e : ℝ, 0 < t ∧ t ≤ 1 ∧ 0 < e ∧ 4*t + e * (-Real.log t) ≤ ε/2 := by
  let t := min 1 (ε/16)
  have ht : 0 < t := by unfold t; positivity
  have hu : t ≤ 1 := min_le_left _ _
  have hl := neg_nonneg.mpr (Real.log_nonpos ht.le hu)
  have hp : 0 < 1 + -Real.log t := by linarith
  let e := (ε/4) / (1 + -Real.log t)
  have hpos : 0 < e := div_pos (by positivity) hp
  have eq : e * (1 + -Real.log t) = ε/4 := div_mul_cancel₀ _ hp.ne'
  refine ⟨t,e,ht,hu,hpos,?_⟩
  have hs : t ≤ ε/16 := min_le_right _ _
  linarith

theorem small_cost {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ a : ℕ in atTop, ∀ᶠ n in atTop,
      ∃ C : HistoryCode (A.X n) (A.Y n) a (A.d n), C.cost ≤ a*ε := by
  obtain ⟨t,e,ht,hu,hp,hc⟩ := tolerances he
  obtain ⟨r,hr⟩ := A.approximate e hp
  obtain ⟨N,hN⟩ := eventually_atTop.1 (A.excess (ε/8) (by positivity))
  obtain ⟨M,hM⟩ := exists_nat_gt ((1 + 2*Real.log 2)/(ε/4))
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop M,
    eventually_ge_atTop (2*r),eventually_ge_atTop 1] with a ha hm har ha1
  obtain ⟨p,f,g,hfg⟩ := hr a ha1
  filter_upwards [hfg,A.information (a+r) p (a+2*r)] with n hn hi
  rw [adjacent] at hi
  refine ⟨⟨r,p,f,g,t,ht⟩,?_⟩
  dsimp only [HistoryCode.cost,historyCost]
  have h1 := hN (a+2*r) (by omega)
  have h2 := mul_le_mul_of_nonneg_right hn (neg_nonneg.mpr (Real.log_nonpos ht.le hu))
  have h3 := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) a)
  have h4 := (div_lt_iff₀ (by positivity : 0 < ε/4)).mp
    (hM.trans_le (Nat.cast_le.mpr hm))
  have h5 := mul_le_mul_of_nonneg_right
    (show ((a+2*r:ℕ):ℝ) ≤ (a:ℝ)*2 by exact_mod_cast (by omega : a+2*r ≤ a*2)) he.le
  linarith

theorem zero_rate {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ a : ℕ in atTop, ∀ᶠ n in atTop,
      entropy (A.X n) (A.Y n) (labels (A.d n) a) ≤ a*ε := by
  filter_upwards [A.small_cost he] with a ha
  filter_upwards [A.positive,ha] with n hn hc
  obtain ⟨C,hC⟩ := hc
  exact (history_bound hn _ _ _ _ C.past C.localSign C.pos).trans hC

end RemoteApprox
end
end Liouville.Residues
