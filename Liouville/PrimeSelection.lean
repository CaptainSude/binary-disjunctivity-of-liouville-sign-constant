import Liouville.PrimeScore
import Liouville.Bands

namespace Liouville.Residues
noncomputable section

structure PrimeScales {k : ℕ} (w : Fin k → Bit) (x : ℕ) (ε : ℝ) where
  hk : 0 < k
  hx : 2 ≤ x
  start : ℕ
  blocks : ℕ
  pos : 0 < start
  M : ℕ → ℕ
  C : ℝ
  nonneg : 0 ≤ C
  budget : 32*C*(((4*k:ℕ):ℝ)+7) < blocks * ε^2 / 8
  band : ∀ j, start ≤ j ∧ j < start*2^blocks → PrimeBand (M j) (2^j)
  next : ∀ j h, M (j+1) = ((band j h).game hk w).modulus
  count : ∀ j h, ((2^j:ℕ):ℝ) ≤ C*j*(band j h).N
  size : ∀ j, start ≤ j ∧ j < start*2^blocks →
    1/((x:ℝ)+1)*M (j+1)*M (j+1) ≤ mass x (x^2)
  code_shift : ∀ j, start ≤ j ∧ j < start*2^blocks →
    let B := 4*k*2^j
    1/((x:ℝ)+1)*((2*B:ℕ):ℝ)*((B:ℝ)+1) ≤ mass x (x^2)
  edge : ∀ j, start ≤ j ∧ j < start*2^blocks →
    2*((2^j:ℕ):ℝ) / mass x (x^2) ≤ ε/4
  shift : ∀ j, start ≤ j ∧ j < start*2^blocks →
    1/((x:ℝ)+1)*((2*2^j:ℕ):ℝ)*(2*((2^j:ℕ):ℝ)) ≤ mass x (x^2)*(ε/4)

namespace PrimeScales
variable {k x : ℕ} {w : Fin k → Bit} {ε : ℝ} (A : PrimeScales w x ε)

include A in
theorem positive : 0 < mass x (x^2) := by linarith [harm_lower A.hx]

def toBands : Bands (frequency w x + frequency (opposite w) x) ε where
  start := A.start
  blocks := A.blocks
  pos := A.pos
  potential j := potential x (A.M j) (4*k*2^j) (2^j) A.C
  score j := if h : A.start ≤ j ∧ j < A.start*2^A.blocks then
    (A.band j h).average w x else 0
  deviation j := if h : A.start ≤ j ∧ j < A.start*2^A.blocks then
    2*((A.band j h).game A.hk w).deviation x else 0
  budget := by
    have hp j := potential_range A.positive (A.M j) (4*k) j A.nonneg
    exact lt_of_le_of_lt (sub_le_self _ (hp _).1) ((hp _).2.trans_lt A.budget)
  comparison := by
    intro j hl hu
    rw [dif_pos ⟨hl,hu⟩, dif_pos ⟨hl,hu⟩]
    exact (A.band j ⟨hl,hu⟩).compare A.hx A.hk w (A.edge j ⟨hl,hu⟩) (A.shift j ⟨hl,hu⟩)
  discrepancy := by
    intro j hl hu
    have hj := And.intro hl hu
    have hs := A.size j hj
    rw [A.next j hj] at hs
    rw [dif_pos hj,A.next j hj,pow_succ (2:ℕ) j,← Nat.mul_assoc (4*k),Nat.mul_two (4*k*2^j)]
    exact ((A.band j hj).game A.hk w).drop (A.band j hj).nonempty A.positive
      (A.band j hj).width A.nonneg (A.count j hj) hs (A.code_shift j hj)

include A in
theorem select (he : 0 < ε) :
    ∃ j, ∃ h : A.start ≤ j ∧ j < A.start*2^A.blocks,
      (A.band j h).average w x ≤ frequency w x + frequency (opposite w) x + ε := by
  obtain ⟨j,hl,hu,hs⟩ := A.toBands.select he
  have hj : A.start ≤ j ∧ j < A.start*2^A.blocks := ⟨hl,hu⟩
  exact ⟨j,hj,by simpa only [toBands,dif_pos hj] using hs⟩

end PrimeScales

structure PrimeSelection {k : ℕ} (w : Fin k → Bit) (x : ℕ) (target ε : ℝ)
    extends PrimeScales w x ε where
  dense : ∀ j h, (band j h).average w x ≤ frequency w x + frequency (opposite w) x + ε →
    target ≤ (band j h).average w x + ε

namespace PrimeSelection

theorem transfer {k x : ℕ} {w : Fin k → Bit} {t ε : ℝ}
    (A : PrimeSelection w x t ε) (he : 0 < ε) :
    t ≤ frequency w x + frequency (opposite w) x + ε + ε := by
  obtain ⟨j,h,hs⟩ := A.toPrimeScales.select he
  exact (A.dense j h hs).trans (by linarith)

end PrimeSelection
end
end Liouville.Residues
