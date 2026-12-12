import Liouville.BlockModel
namespace Liouville.Interval
open Filter Residues Fit Sliding
noncomputable section
variable {a : ℝ} {X : ℕ → ℕ}

structure ReturnCatalog (a : ℝ) (X : ℕ → ℕ) where
  D : Catalog
  d : ℕ
  degree : 0 < d
  inverse : D.Inverse d
  short : ∀ c, ShortIntervals (D.O c)
  b : ℝ
  room : ReindexRoom a b 0
  positive : 0 < a
  grows : Tendsto X atTop atTop
  large : ∀ n, 2 ≤ X n

namespace ReturnCatalog
variable (P : ReturnCatalog a X)

theorem wide : 9*a ≤ P.b := by
  have hr := P.room
  change a*8*((2:ℕ)^0 + 1 : ℕ) ≤ P.b-8*a at hr
  norm_num at hr
  linarith [P.positive]

def schedule : Schedule a X := catalogSchedule P.D P.grows P.positive P.wide

def tests (i c n : ℕ) := P.D.menu c (returnWidth a P.b i (X n))

def windows (i : ℕ) : WindowsModel X (P.tests i) (2^P.d) :=
  P.schedule.windows strictMono_id P.large (2*i+5) P.degree P.inverse

def scheme (i : ℕ) : Scheme X (P.tests i) (2^P.d) := (P.windows i).scheme

theorem nested : NestedLaw P.scheme := by
  refine ⟨?_,?_,P.grows,?_⟩
  · intro ζ hz
    obtain ⟨c,ρ,hp,hh⟩ := P.inverse 1 ζ zero_lt_one hz
    refine ⟨c,ρ,hp,Eventually.of_forall fun i => ?_⟩
    filter_upwards [(P.schedule.grows (2*i+5)).eventually hh] with n hn
    exact P.D.single (P.large n) (P.schedule.pos (2*i+5) n) P.degree hp hn
  · intro c e he
    refine ⟨c,Eventually.of_forall fun i => ?_⟩
    filter_upwards [(P.windows i).narrow 1 e zero_lt_one he] with n hn
    intro f hf g hg
    obtain ⟨b,hb,hin,hout⟩ := glue (P.large n) (P.schedule.pos (2*i+5) n) (P.D.zero c) g hg
    exact ⟨b,hb,((P.windows i).layout n).joined zero_le_one he.le hn hf g b
      ((P.windows i).unit c n b hb) hin hout⟩
  intro c
  refine ⟨P.D.O c,a,P.b,fun i => 2*i+4,P.short c,P.positive,by linarith [P.wide,P.positive],?_,
    Eventually.of_forall fun i => Eventually.of_forall fun n => fun g hg => hg⟩
  exact tendsto_atTop_mono (fun i => by change i ≤ 2*i+4; omega) tendsto_id

end ReturnCatalog
end
end Liouville.Interval
