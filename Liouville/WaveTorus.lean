import Liouville.WaveRational
import Mathlib.Topology.TietzeExtension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Topology.Instances.AddCircle.Real
namespace Liouville.Abelian
noncomputable section

abbrev Torus (b : ℕ) := Fin b → Real.Angle
variable {b : ℕ}

def angles (a : Fin b → ℝ) : Torus b := fun j => (a j : Real.Angle)

def circles (x : Torus b) : Point b := fun j => ((x j).cos,(x j).sin)

theorem circles_injective : Function.Injective (@circles b) := by
  intro x y he
  funext j
  have h := congrFun he j
  unfold circles at h
  generalize x j = u at h ⊢
  generalize y j = v at h ⊢
  induction u using Real.Angle.induction_on with
  | h u =>
    induction v using Real.Angle.induction_on with
    | h v => exact Real.Angle.cos_sin_inj (congrArg Prod.fst h) (congrArg Prod.snd h)

theorem torus_extension (F : C(Torus b, ℝ)) :
    ∃ f : C(Point b, ℝ), ∀ a, f (wrap a) = F (angles a) := by
  letI : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
  letI : CompactSpace Real.Angle := inferInstanceAs (CompactSpace (AddCircle (2*Real.pi)))
  have hc : Continuous (@circles b) := continuous_pi fun j =>
    (Real.Angle.continuous_cos.comp (continuous_apply j)).prodMk
      (Real.Angle.continuous_sin.comp (continuous_apply j))
  obtain ⟨f,hf⟩ := F.exists_extension' (hc.isClosedEmbedding circles_injective)
  exact ⟨f,fun a => congrFun hf (angles a)⟩

end
end Liouville.Abelian
