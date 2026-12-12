import Liouville.ReturnLength
namespace Liouville.Interval
open Filter Fit Residues
noncomputable section

structure BandRoute (a b : ℝ) (x i : ℕ) (f c z : Row) (ε C : ℝ)
    (m : ℕ) (S : Tiles m) {d : ℕ} (A : ReturnSampler 0) (B : ReturnSampler d)
    (J : ℕ) where
  U : ℕ → ℝ
  initial : U 1 ^ m ≤ S.total f
  nonneg : ∀ r, 0 ≤ U r
  linear : ∀ r, 1 ≤ r → r < stopAt a i x →
    ReturnPieces A.D 0 A.c A.e A.L (tolerance i/12) (positiveLen b x) 1 J
      (bandPrimes (radius a x))
      (fun l => pair x (x^2) (dilate l.val c) (dilate (r*l.val) f) - pair x (x^2) c (dilate r f))
  cube : ∀ r, 1 ≤ r → r < stopAt a i x →
    ReturnPieces B.D d B.c B.e B.L ((tolerance i/12)^m) (returnWidth a b i x) r J
      (bandPrimes (radius a x)) (fun l => U (r*l.val)^m - U r^m)
  endTiles : ∀ s, stopAt a i x ≤ s → s ≤ stopAt a i x * strideCap a x →
    s * positiveLen b x ≤ returnWidth a b i x → returnWidth a b i x ≤ s * width a b 5 x →
    Terminal (m-1) (pair x (x^2) z (dilate s f)) ε C (U s)

variable {a b ε C : ℝ} {x i m d J R H : ℕ} {f c z : Row} {S : Tiles m}
  {A : ReturnSampler 0} {B : ReturnSampler d}

def BandRoute.route (P : BandRoute a b x i f c z ε C m S A B J)
    (ha : 0 < a) (hx : 1 ≤ Real.log x) (hj : 0 < J)
    (hc : strideCap a x ≤ positiveLen (2*a) x ^ 5)
    (hr : R * strideCap a x ^ 2 * J ≤ positiveLen b x)
    (hh : H * strideCap a x ^ 2 * J ≤ width a b 5 x) :
    Route (bandPrimes (radius a x)) x (x^2) (2*(i+1)) f c z
      (tolerance i) ε C m S A B R H where
  U := P.U
  Q := positiveLen (2*a) x
  M := strideCap a x
  T := stopAt a i x
  lower := stop_prime ha hx
  upper := band_le_cap
  positive := le_max_left _ _
  cutoff := stop_pos _ _ _
  length := stop_length _ _ _
  prime j := (logBand_mem.mp j.property).1
  injective := fun _ _ h => Subtype.ext h
  initial := P.initial
  nonneg := P.nonneg
  linear r h t := (P.linear r h t).baseExpand hr hj
  cube r h t := (P.cube r h t).expand hh h t hj
  endTiles s h t := P.endTiles s h t (terminal_range hc h t).1 (terminal_range hc h t).2

end
end Liouville.Interval
