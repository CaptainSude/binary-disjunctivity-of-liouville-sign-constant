import Liouville.ReturnLocal
import Liouville.ReturnRows
namespace Liouville.Interval
open Filter Fit Finset Residues
noncomputable section

def PieceLaw (D : Catalog) (d : ℕ) (a b : ℝ) :=
  ∀ i c e : ℕ, ∃ (J : ℕ) (A : ReturnSampler 0) (B : ReturnSampler d), 0 < J ∧
    ∀ᶠ x : ℕ in atTop, ∀ hx : 2 ≤ x,
      let W := returnWidth a b i x
      let p := bandPrimes (radius a x)
      ∀ f g, (D.O c).onTiles W f → (D.O e).onTiles (positiveLen b x) g →
      ∀ r, 1 ≤ r → r < stopAt a i x →
        Nonempty (ReturnPieces A.D 0 A.c A.e A.L (tolerance i/12/2) (positiveLen b x) 1 J p
          (fun l => lineDiff hx W r f g (p l))) ∧
        Nonempty (ReturnPieces B.D d B.c B.e B.L ((tolerance i/12)^(2^d)) W r J p
          (fun l => cubeDiff hx W d r f (p l)))

variable {a : ℝ} {X : ℕ → ℕ} (P : ReturnCatalog a X)

theorem ReturnCatalog.local_of_pieces (law : PieceLaw P.D P.d a P.b)
    {v w : ℕ → ℕ → Row}
    (hv : ∀ i, ∃ c, ∀ᶠ n in atTop, (P.D.O c).onTiles (positiveLen P.b (X n)) (v i n))
    (hw : ∀ j, ∃ c, ∀ᶠ n in atTop, (P.D.O c).onTiles (width a P.b (4*(j+1)+2) (X n)) (w j n)) :
    P.LocalPieces v w := by
  intro i j hj h η N
  obtain ⟨e,he⟩ := hv i
  obtain ⟨u,hu⟩ := hw j
  obtain ⟨c,hc⟩ := P.D.fit_probe u h η N
  obtain ⟨J,A,B,hJ,hp⟩ := law i c e
  refine ⟨J,A,B,hJ,?_⟩
  filter_upwards [P.grows.eventually hp,he,hu] with n hn hn' hw'
  intro f hf
  have htiles : w j n ∈ P.D.menu u (returnWidth a P.b i (X n)) :=
    Catalog.refine_tiles (width_pos _ _ _ _) (Interval.nested _ _
      (show 2*i+5 ≤ 4*(j+1)+2 by omega) _) hw'
  exact hn (P.large n) f _ (hc _ _ f htiles hf) hn'

theorem ReturnCatalog.bottom_of_probe (hd : ∀ c, SmoothClass P.d (P.D.O c))
    {v w : ℕ → Row} {j : ℕ}
    (hw : ∃ c, ∀ᶠ n in atTop, (P.D.O c).onTiles (width a P.b (4*(j+1)+2) (X n)) (w n))
    (hc : Tendsto (fun n => meanOn (X n) (fun t => (v n t - w n t)^2)) atTop (nhds 0)) :
    BottomApprox P v (tolerance j) := by
  obtain ⟨c,h⟩ := hw
  refine ⟨P.D.O c,hd c,?_⟩
  have ht := tolerance_pos j
  filter_upwards [h,hc.eventually (gt_mem_nhds (by positivity : 0 < (tolerance j/4)^2))] with n hn hh
  exact ⟨w n,P.D.unit (width_pos _ _ _ _) c _ hn,
    Catalog.refine_tiles (width_pos _ _ _ _) (Interval.nested _ _
      (show 5 ≤ 4*(j+1)+2 by omega) _) hn,hh⟩

end
end Liouville.Interval
