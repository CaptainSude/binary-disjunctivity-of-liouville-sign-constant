import Liouville.PieceLaw
import Liouville.BlockBridge
namespace Liouville.Interval
open Windows Filter Residues OrbitPredictor Generated Sliding
noncomputable section

theorem ReindexRoom.zero {a b : ℝ} {d : ℕ} (ha : 0 < a) (hr : ReindexRoom a b d) :
    ReindexRoom a b 0 := by
  change a*8*((2:ℕ)^d+1 : ℕ) ≤ b-8*a at hr
  change a*8*((2:ℕ)^0+1 : ℕ) ≤ b-8*a
  apply le_trans _ hr
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    (Nat.add_le_add_right (Nat.one_le_pow d 2 (by decide)) 1)) (by positivity)

namespace BandData
variable {k : ℕ} {X : ℕ → ℕ} {Q : Marks} {O : OrbitClass} {b : ℝ}
    (B : BandData O b) (hx : Tendsto X atTop atTop) (F : ForecastRows k X Q O b)
    (S : SeedLimits ((F.orbit hx B.pos B.small B.room).predictor hx))

theorem blocks_of_pieces (hm : MertensInput) (room : ReindexRoom B.a b 0)
    (hs : ∀ c, ShortIntervals (B.D.O c)) (law : PieceLaw B.D B.d B.a b) :
    B.BlockPlans hx F S hm := by
  let A := forecastSchedule B.D S
  let L := TestMenus.chosen (S := S) A.menus
  let P := L.atoms.basis hx
  let Z : ReturnCatalog P.data.a P.data.W.X :=
    ⟨B.D,B.d,B.compatible.positive,B.compatible.inverse,hs,b,room,P.data.pos,
      P.data.grows,P.data.W.large⟩
  have ha := B.compatible.align S
  intro m
  let x := fun i => P.generator L.depth (4*(i+1)+2) (m i)
  let v := fun i => (P.data.A hm).v (P.inc hm (x i))
  let w := fun i => P.data.v (x i)
  have hw (i) : ∃ c, ∀ᶠ n in atTop, (Z.D.O c).onTiles
      (width P.data.a Z.b (4*(i+1)+2) (P.data.W.X n)) (w i n) := by
    obtain ⟨c,hc⟩ := ha.source (4*(i+1)+2) (m i)
    exact ⟨c,hc.mono fun n hn => hn.1⟩
  have hmem (i) : P.inc hm (x i) ∈ (P.data.A hm).G :=
    ⟨x i,P.generator_mem L.depth _ (m i),rfl⟩
  have hv (i) : ∃ c, ∀ᶠ n in atTop, (Z.D.O c).onTiles
      (positiveLen Z.b (P.data.W.X n)) (v i n) := by
    let D := P.data.slices hm
    obtain ⟨c,hc⟩ := ha.any_row _ (D.reps.good _ (hmem i))
    refine ⟨c,hc.mono fun n hn => ?_⟩
    change (Z.D.O c).onTiles (width P.data.a Z.b 0 (P.data.W.X n)) (v i n) at hn
    simpa only [width,pow_zero,mul_one] using hn
  exact ⟨Z.model (fun i => (P.data.A hm).bounded _ (hmem i))
    (fun j => Z.bottom_of_probe B.compatible.direct (hw j) (P.probe_close hm L.depth _ (m j)))
    (Z.local_of_pieces law hv hw)⟩

end BandData
end
end Liouville.Interval
