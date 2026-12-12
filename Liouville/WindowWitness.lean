import Liouville.ResidualRule
namespace Liouville.OrbitPredictor
open Windows Residues Filter Finset
noncomputable section

structure TestMenus (a : ℝ) (Y : ℕ → ℕ) where
  menu : ℕ → ℕ → ℕ → Set (ℕ → ℝ)
  inhabited : ∀ i c n, (menu i c n).Nonempty
  unit : ∀ i c n, ∀ f ∈ menu i c n, ∀ t, |f t| ≤ 1
  tiles : ∀ i c (g : Rows), (∀ n, g n ∈ menu i c n) → LocalRows a Y g

def score (x : ℕ) (r f : ℕ → ℝ) := |meanOn x (fun t => r t * f t)|

theorem score_le (x : ℕ) (r f : ℕ → ℝ) (hf : ∀ t, |f t| ≤ 1) :
    score x r f ≤ meanOn x (fun t => |r t|) := by
  have hm : 0 ≤ mass x (x^2) := sum_nonneg fun _ _ => by positivity
  unfold score meanOn weightedSum
  rw [abs_div,abs_of_nonneg hm]
  apply div_le_div_of_nonneg_right _ hm
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j _
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 1/((j:ℝ)+1)),abs_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) (hf _)) (by positivity)

namespace TestMenus
variable {a : ℝ} {Y : ℕ → ℕ} (M : TestMenus a Y)

theorem near (i c n : ℕ) (r : ℕ → ℝ) :
    ∃ f ∈ M.menu i c n, ∀ g ∈ M.menu i c n,
      score (Y n) r g ≤ score (Y n) r f + 1/((n:ℝ)+1) := by
  let T := score (Y n) r '' M.menu i c n
  have hb : BddAbove T := by
    refine ⟨meanOn (Y n) (fun t => |r t|),?_⟩
    rintro _ ⟨f,hf,rfl⟩
    exact score_le _ _ _ (M.unit i c n f hf)
  have hs : sSup T - 1/((n:ℝ)+1) < sSup T := sub_lt_self _ (by positivity)
  obtain ⟨_,⟨f,hf,rfl⟩,h⟩ := exists_lt_of_lt_csSup ((M.inhabited i c n).image _) hs
  refine ⟨f,hf,fun g hg => ?_⟩
  exact (le_csSup hb (Set.mem_image_of_mem _ hg)).trans (sub_lt_iff_lt_add.mp h).le

def pick (i c : ℕ) (r : Rows) : Rows := fun n => (M.near i c n (r n)).choose

theorem mem (i c : ℕ) (r : Rows) (n : ℕ) : M.pick i c r n ∈ M.menu i c n :=
  (M.near i c n (r n)).choose_spec.1

theorem good (i c : ℕ) (r : Rows) :
    Generated.Bounded (M.pick i c r) 1 ∧ LocalRows a Y (M.pick i c r) :=
  ⟨fun n => M.unit i c n _ (M.mem i c r n),M.tiles i c _ (M.mem i c r)⟩

variable {k : ℕ} {X : ℕ → ℕ} {Q : Marks} {P : OrbitPredictor k X Q}
    {hx : Tendsto X atTop atTop} {S : SeedLimits (P.predictor hx)}

def Captures (D : TestMenus P.a (X ∘ S.φ)) (L : P.Library hx S) : Prop :=
  ∀ q : Query, ∃ j, ∀ n, ∀ g ∈ D.menu (q.layer+1) q.complexity n,
    let r := residual P.a (X ∘ S.φ) q L.entries n
    score (X (S.φ n)) r g ≤
      score (X (S.φ n)) r ((L.atoms.basis hx).selected L.depth (q.layer+1) j n) +
        1/((n:ℝ)+1)

theorem library (D : TestMenus P.a (X ∘ S.φ)) : ∃ L : P.Library hx S, D.Captures L ∧
    ∀ j, L.entries j = (0,P.g ∘ S.φ) ∨ ∃ c, ∀ n, (L.entries j).2 n ∈ D.menu (L.depth j) c n := by
  obtain ⟨L,hor,hL⟩ := witness_library (S := S) D.pick D.good
  refine ⟨L,?_,?_⟩
  · intro q
    obtain ⟨j,hj⟩ := hL q
    refine ⟨j,fun n g hg => ?_⟩
    rw [hj]
    exact (D.near _ _ n _).choose_spec.2 g hg
  intro j
  rcases hor j with h | ⟨c,r,h⟩
  · exact .inl h
  rw [h]
  exact .inr ⟨c,D.mem _ _ _⟩

end TestMenus
end
end Liouville.OrbitPredictor
