import Liouville.ReturnDifferences
namespace Liouville.Interval
open Fit Filter Finset Residues
noncomputable section
variable {a : ℝ} {X : ℕ → ℕ} (P : ReturnCatalog a X)

def ReturnCatalog.LocalPieces (v w : ℕ → ℕ → Row) :=
  ∀ i, ∀ j ≥ i, ∀ h η N,
    ∃ (J : ℕ) (A : ReturnSampler 0) (B : ReturnSampler P.d), 0 < J ∧
      ∀ᶠ n in atTop, ∀ f, Reach (insert (w j n) (P.tests i h n)) η N f →
        ∀ r, 1 ≤ r → r < stopAt a i (X n) →
        let W := returnWidth a P.b i (X n)
        let p := bandPrimes (radius a (X n))
        Nonempty (ReturnPieces A.D 0 A.c A.e A.L (tolerance i/12/2) (positiveLen P.b (X n)) 1 J p
          (fun l => lineDiff (P.large n) W r f (v i n) (p l))) ∧
        Nonempty (ReturnPieces B.D P.d B.c B.e B.L ((tolerance i/12)^(2^P.d)) W r J p
          (fun l => cubeDiff (P.large n) W P.d r f (p l)))

def ReturnCatalog.model {v w : ℕ → ℕ → Row} (hv : ∀ i n t, |v i n t| ≤ 1)
    (hz : ∀ l, BottomApprox P (v l) (tolerance l)) (hm : P.LocalPieces v w) :
    BlockModel a X v w := by
  refine ⟨2^P.d,P.tests,P.scheme,P.nested,P.b,P.room,?_⟩
  intro l
  obtain ⟨C,hc,ht⟩ := P.terminal (tolerance_pos l) (hz l)
  refine ⟨C,hc,?_⟩
  intro i j hj h η N
  obtain ⟨J,A,B,hJ,hp⟩ := hm i j hj h η N
  refine ⟨P.d,J,A,B,hJ,?_⟩
  have hb : 0 < P.b := by linarith [P.positive,P.wide]
  have he : 0 < tolerance i/12/16 := by have := tolerance_pos i; positivity
  filter_upwards [hp,ht i,P.grows.eventually (cap_fifth P.positive),
    P.grows.eventually (width_tiny P.positive hb (2*i+5) he)] with n hn hterm hcap hw
  intro f hf
  let W := returnWidth a P.b i (X n)
  refine ⟨{
    U := fun r => normAt (P.large n) W P.d r f
    initial := (P.first i n f).le
    nonneg := fun r => normAt_pos _ _ P.degree r f
    linear := ?_
    cube := ?_
    endTiles := fun s hs _ hl hu => Classical.choice (hterm f hf.bound s hs hl hu) }⟩
  · intro r hr ht'
    apply (Classical.choice (hn f hf r hr ht').1).adjust
    intro u
    have hu : 0 < u.val := (logBand_mem.mp u.property).1.pos
    have hle : r*u.val ≤ W := by
      rw [show W = _ from stop_width a P.b i (X n)]
      exact Nat.mul_le_mul ht'.le ((band_le_cap u).trans (hcap.trans
        (Nat.le_mul_of_pos_left _ (len_pos _ _))))
    exact line_gap _ hr he hw.1 hw.2 f _ hf.bound (hv i n) hu hle
  intro r hr ht'
  simp only [normAt_power _ _ P.degree]
  exact Classical.choice (hn f hf r hr ht').2

end
end Liouville.Interval
