import Liouville.CountTest

namespace Liouville.Residues
noncomputable section

/-- The hypotheses needed to apply the finite arithmetic estimate to a limiting
covariance. Code cost is in nats per site. The last estimate accounts for
translation, label approximation and centering at the finite prime band. -/
structure CodedWindow (j : ℕ) (cov ε : ℝ) where
  I : Type
  C : Type
  [fi : Fintype I]
  [di : DecidableEq I]
  [fc : Fintype C]
  B : ℕ
  X : ℕ
  Y : ℕ
  p : I → ℕ
  A : Book I C B
  code : ℕ → C
  pos : ∀ j, 0 < p j
  coprime : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j)
  short : ∀ j, B ≤ p j
  length : 0 < B
  test_eq : ∀ i x, A.test i x = countTest p j i.val x
  mass_pos : 0 < mass X Y
  cost : weightedSum X Y (fun n => A.price (code n)) ≤ mass X Y * ε
  size : 1/(B:ℝ) ≤ ε
  collisions : loss p B ≤ ε
  period : (1/((X:ℝ)+1)) * (∏ j, p j : ℕ) ≤ mass X Y * ε
  approximation : |cov - weightedSum X Y (fun n =>
    A.score (code n) (actualBlock p B n)) / mass X Y| ≤ ε

namespace CodedWindow
attribute [local instance] fi di fc
variable {j : ℕ} {cov ε : ℝ}

include ε in
theorem estimate (W : CodedWindow j cov ε) {t : ℝ} (ht : |t| ≤ 1/2) :
    t * cov ≤ 2*t^2 + 5*ε := by
  let s := weightedSum W.X W.Y (fun n =>
    W.A.score (W.code n) (actualBlock W.p W.B n))
  have hz : W.A.centered W.p := by
    intro i
    simp_rw [W.test_eq]
    exact count_centered W.p W.pos j i.val
  have hh := W.A.harmonic_score W.p W.pos W.coprime W.short W.length hz
    W.code W.X W.Y ht
  have he : t * (s / mass W.X W.Y) ≤ 2*t^2 + 4*ε := by
    rw [← mul_div_assoc,div_le_iff₀ W.mass_pos]
    unfold s
    linarith [W.cost,W.period,mul_le_mul_of_nonneg_left
      (add_le_add W.size W.collisions) W.mass_pos.le]
  have ha : |cov - s / mass W.X W.Y| ≤ ε := W.approximation
  have hd := mul_le_of_le_one_left (abs_nonneg (cov - s / mass W.X W.Y))
    (ht.trans (by norm_num : (1:ℝ)/2 ≤ 1))
  rw [← abs_mul] at hd
  linarith [(abs_le.mp (hd.trans ha)).2]

theorem zero (h : ∀ δ : ℝ, 0 < δ → Nonempty (CodedWindow j cov δ)) : cov = 0 := by
  have aux (t : ℝ) (ht : |t| ≤ 1/2) : t*cov ≤ 2*t^2 := by
    apply le_of_forall_pos_le_add
    intro δ hd
    obtain ⟨W⟩ := h (δ/5) (by positivity)
    linarith [W.estimate ht]
  by_contra hn
  let u := min (|cov|/4) (1/2)
  have hu : 0 < u := lt_min (by positivity) (by norm_num)
  have hl : u ≤ |cov|/4 := min_le_left _ _
  have hb : u ≤ 1/2 := min_le_right _ _
  have he : u * |cov| ≤ 2*u^2 := by
    rcases le_total 0 cov with hp|hp
    · rw [abs_of_nonneg hp]
      exact aux u (by rwa [abs_of_nonneg hu.le])
    · rw [abs_of_nonpos hp]
      linarith [aux (-u) (by rwa [abs_neg,abs_of_nonneg hu.le])]
  nlinarith

end CodedWindow
end
end Liouville.Residues
