import Liouville.Trim
import Liouville.PolynomialSplit

namespace Liouville.Subgrid
open Finset
noncomputable section

/-- The analytic input at one dimension. Each bad prime either participates
in the restricted-box alternative, or a full-box witness is already available. -/
structure Witnesses (B : ℕ) (bad : Finset ℕ) where
  k : ℕ
  H : Type
  [fh : Fintype H]
  count : Fintype.card H ≤ B
  d : ℕ
  Y : ℕ
  N : ℕ
  L : ℝ
  coeff : H → Index k d → ℝ
  pos : 0 < N
  size : 1 ≤ L
  large : 2*allowance k d L*(scale k d)^(k*d)*(Y:ℝ)^2 < N
  prime : ∀ p ∈ bad, Nat.Prime p
  limit : ∀ p ∈ bad, p ≤ Y
  width : Y ≤ N
  F : (Fin k → ℕ) → ℝ
  bounded : ∀ x, |F x| ≤ 1
  haar : ℝ
  δ : ℝ
  tolerance : 0 < δ
  discrepancy : ∀ p ∈ bad, ∃ b : Fin k → ℕ, (∀ i, b i < p) ∧
    δ < |gridMean N p b F - boxMean N F|
  edge : 16*(k:ℝ)*2^k*Y ≤ δ*N
  leibman : ∀ q : ℕ, 0 < q → q ≤ N → ∀ b : Fin k → ℕ, (∀ i, b i < q) →
    δ/4 < |boxMean (N/q) (sample F q b) - haar| →
    ∃ h : H, ∃ y : Multi k d → ℝ,
      (∀ z : Fin k → ℕ, poly (coeff h) (fun i => (q:ℝ)*z i + b i) =
        clearing k d * choosePoly y z) ∧
      ∀ m, 1 ≤ deg m → Near (y m) (L/((N/q:ℕ):ℝ)^deg m)

namespace Witnesses
variable {B : ℕ} {bad : Finset ℕ} (W : Witnesses B bad)

theorem restricted {q : ℕ} (hp : 0 < q) (hq : q ≤ W.N) (b : Fin W.k → ℕ)
    (hb : ∀ i, b i < q) (h : W.δ/4 < |boxMean (W.N/q) (sample W.F q b) - W.haar|) :
    ∃ χ, BinomialInput (W.coeff χ) q (fun i => (b i:ℤ)) W.N W.L := by
  obtain ⟨χ,y,he,hy⟩ := W.leibman q hp hq b hb h
  obtain ⟨h₁,h₂⟩ := floor_grid hp hq
  exact ⟨χ,W.N/q,h₁,h₂,y,by simpa using he,hy⟩

theorem alternative :
    (∃ h, BinomialInput (W.coeff h) 1 (fun _ => 0) W.N W.L) ∨
    (∀ p ∈ bad, ∃ h, ∃ b : Fin W.k → ℤ, (∀ i, |(b i:ℝ)| ≤ W.N) ∧
      BinomialInput (W.coeff h) p b W.N W.L) := by
  by_cases h : W.δ/2 < |boxMean W.N W.F - W.haar|
  · left
    have he : sample W.F 1 (fun _ => 0) = W.F := by funext x; simp [sample]
    have hp : W.δ/4 < |boxMean (W.N/1) (sample W.F 1 (fun _ => 0)) - W.haar| := by
      rw [he,Nat.div_one]
      linarith [W.tolerance]
    simpa using W.restricted (by decide : 0 < 1) W.pos (fun _ => 0) (fun _ => Nat.zero_lt_one) hp
  right
  intro p hp
  have hq := (W.limit p hp).trans W.width
  have hpos := (W.prime p hp).pos
  obtain ⟨b,hb,hd⟩ := W.discrepancy p hp
  obtain ⟨h₁,h₂⟩ := floor_grid hpos hq
  have hbd : boundary W.k (W.N/p) ≤ W.δ/4 := by
    apply boundary_small h₁
    apply le_of_mul_le_mul_right _ (by exact_mod_cast hpos : 0 < (p:ℝ))
    have hl := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (W.limit p hp))
      (show 0 ≤ 16*(W.k:ℝ)*2^W.k by positivity)
    linarith [W.edge,mul_le_mul_of_nonneg_left h₂ W.tolerance.le]
  have ht := (grid_trim hq hb W.F W.bounded hpos).trans hbd
  have he : W.δ/4 < |boxMean (W.N/p) (sample W.F p b) - W.haar| := by
    have ha := abs_sub_le (gridMean W.N p b W.F) (boxMean (W.N/p) (sample W.F p b))
      (boxMean W.N W.F)
    have hc := abs_sub_le (boxMean (W.N/p) (sample W.F p b)) W.haar (boxMean W.N W.F)
    rw [abs_sub_comm W.haar] at hc
    linarith
  obtain ⟨χ,hχ⟩ := W.restricted hpos hq b hb he
  refine ⟨χ,_,?_,hχ⟩
  intro i
  rw [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.mpr ((hb i).le.trans hq)
end Witnesses

def Witnesses.Split {B bad} (W : Witnesses B bad) (h : W.H) :=
  ∃ (a : Index W.k W.d → ℤ) (v : Index W.k W.d → ℝ),
    (∀ i, |v i| ≤ allowance W.k W.d W.L*(scale W.k W.d)^(W.k*W.d)) ∧
    ∀ z : Fin W.k → ℤ, poly (W.coeff h) (fun i => (z i:ℝ)) =
      (intPoly a z:ℝ) + poly v (fun i => (z i:ℝ)/W.N)

theorem Witnesses.find {B bad} (W : Witnesses B bad) (many : B < bad.card) :
    ∃ h, W.Split h := by
  letI := W.fh
  have hN : 0 < (W.N:ℝ) := by exact_mod_cast W.pos
  have hl := allowance_pos W.size W.k W.d
  have ha : 0 ≤ W.L := zero_le_one.trans W.size
  have he : ∃ h, ∀ i, Near (W.coeff h i) (radius (W.k*W.d) W.N
      (allowance W.k W.d W.L) (scale W.k W.d) order i) := by
    rcases W.alternative with ⟨h,hh⟩ | ht
    · exact ⟨h,hh.full hN ha⟩
    · apply polynomial_character hN hl W.large bad W.prime W.limit W.coeff _
        (W.count.trans_lt many)
      intro p hp
      obtain ⟨h,b,hb,hgrid⟩ := ht p hp
      exact ⟨h,b,hb,hgrid.control hN ha⟩
  obtain ⟨h,hh⟩ := he
  exact ⟨h,split_poly hN (zero_le_one.trans hl) _ hh⟩

/-- Upper bounds B cover the number of characters, the exceptional primes
dividing a period, and the number of pieces at each node. Direct cardinality bounds close a branch. Empty pieces pad
a partition. The geometric reduction must supply the child tests. -/
def Reduction (B : ℕ) : ℕ → Finset ℕ → Prop
  | 0, bad => bad = ∅
  | d+1, bad => bad.card ≤ B ∨ ∃ W : Witnesses B bad,
      ∀ h, W.Split h → ∃ (exceptional : Finset ℕ) (piece : Fin B → Finset ℕ),
        exceptional.card ≤ B ∧ bad ⊆ exceptional ∪ univ.biUnion piece ∧
        ∀ i, Reduction B d (piece i)

def cap (B : ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => B + B * cap B d

theorem Reduction.card {B d : ℕ} {bad : Finset ℕ} (h : Reduction B d bad) :
    bad.card ≤ cap B d := by
  induction d generalizing bad with
  | zero => simp [Reduction] at h; simp [h]
  | succ d ih =>
    rw [Reduction] at h
    rcases h with hsmall|⟨W,split⟩
    · rw [cap]; exact hsmall.trans (Nat.le_add_right _ _)
    ·
      rw [cap]
      by_cases hs : bad.card ≤ B
      · exact hs.trans (Nat.le_add_right _ _)
      obtain ⟨χ,hχ⟩ := W.find (by omega)
      obtain ⟨ex,piece,hx,cover,child⟩ := split χ hχ
      refine (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add hx ?_))
      refine card_biUnion_le.trans ?_
      simpa using sum_le_sum (s := univ) (fun i _ => ih (child i))

end
end Liouville.Subgrid
