import Liouville.IntervalTests
namespace Liouville.Interval
open Fit Finset Filter Residues OrbitPredictor
noncomputable section
variable {a : ℝ} {Y : ℕ → ℕ} {k : ℕ}

structure Schedule (a : ℝ) (Y : ℕ → ℕ) where
  D : Catalog
  length : ℕ → ℕ → ℕ
  pos : ∀ i n, 0 < length i n
  grows : ∀ i, Tendsto (length i) atTop atTop
  long : ∀ i, ∀ᶠ n in atTop, strideCap a (Y n) * blockLen a (Y n) ≤ length i n
  narrow : ∀ i, ∀ R e : ℝ, 0 < R → 0 < e → ∀ᶠ n in atTop,
    (length i n:ℝ)*R ≤ ((Y n:ℝ)+1)*e

namespace Schedule
variable (A : Schedule a Y)

def menus : TestMenus a Y where
  menu i c n := A.D.menu c (A.length i n)
  inhabited i c _ := ⟨0,fun _ => ⟨_,A.D.zero c,fun _ _ => rfl⟩⟩
  unit i c n := A.D.unit (A.pos i n) c
  tiles i c g h := by
    refine ⟨A.D.O c,?_⟩
    filter_upwards [A.long i] with n hn
    exact ⟨A.length i n,hn,h n⟩

variable {φ : ℕ → ℕ} (hφ : StrictMono φ) (hy : ∀ n, 2 ≤ Y (φ n)) (i : ℕ)
    (hk : 0 < k) (hi : A.D.Inverse k)

include hφ hi in
def windows : WindowsModel (Y ∘ φ) (fun c n => A.menus.menu i c (φ n)) (2^k) where
  order := by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hk
  layout n := layout (hy n) (A.length i (φ n))
  model n := A.D.localModel (hy n) (A.pos i (φ n)) hk
  narrow R e hr he := hφ.tendsto_atTop.eventually (A.narrow i R e hr he)
  unit c n := A.menus.unit i c (φ n)
  close c η N := by
    obtain ⟨d,hd⟩ := A.D.close c η N
    exact ⟨d,Eventually.of_forall fun _ => hd _⟩
  vertices := by
    refine ⟨cost k,by unfold cost; positivity,Eventually.of_forall fun n => ?_⟩
    exact (blocks (hy n) (A.pos i (φ n))).vertices hk (fun c j => Piece (A.D.O c) j)
  inverse R ζ hr hz := by
    obtain ⟨c,ρ,hp,h⟩ := hi R ζ hr hz
    refine ⟨c,ρ,hp,?_⟩
    filter_upwards [((A.grows i).comp hφ.tendsto_atTop).eventually h] with n hn
    exact A.D.single (hy n) (A.pos i (φ n)) hk hp hn
  glue c := ⟨c,Eventually.of_forall fun n => glue (hy n) (A.pos i (φ n)) (A.D.zero c)⟩

end Schedule
end
end Liouville.Interval
