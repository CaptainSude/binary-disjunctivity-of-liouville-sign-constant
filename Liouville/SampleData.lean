import Liouville.SampleExtract
import Liouville.ScalarBridge
namespace Liouville.Sample.Family
open Residues Windows Filter Topology
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℝ V] (F : Family V) (L : F.Limits)

def restrict : V →ₗ[ℝ] Rows where
  toFun x n := F.v x (L.φ n)
  map_add' x y := by ext; simp
  map_smul' r x := by ext; simp

theorem gram_limit (x y : V) :
    ∃ c, Tendsto (gram (F.X ∘ L.φ) (F.restrict L) x y) atTop (𝓝 c) := by
  obtain ⟨r,u,hu,rfl⟩ := F.scale x
  obtain ⟨s,w,hw,rfl⟩ := F.scale y
  obtain ⟨c,h⟩ := L.limit _ hu _ hw (.inr (some none))
  refine ⟨r*s*c, ((h.const_mul (r*s))).congr ?_⟩
  intro n
  simp only [gram,Function.comp_apply,map_smul,Pi.smul_apply,smul_eq_mul,stat,← mean_mul]
  congr 1
  funext t
  change r*s*(F.v u (L.φ n) t * F.v w (L.φ n) t) =
    r * F.v u (L.φ n) t * (s * F.v w (L.φ n) t)
  ring

theorem sign_limit (x : V) : ∃ c, Tendsto (fun n => meanOn (F.X (L.φ n))
    (fun t => sign t * F.v x (L.φ n) t)) atTop (𝓝 c) := by
  obtain ⟨r,y,hy,rfl⟩ := F.scale x
  obtain ⟨c,h⟩ := L.limit _ hy _ hy (.inl none)
  refine ⟨r*c,(h.const_mul r).congr ?_⟩
  intro n
  simp only [stat,observe,map_smul,Pi.smul_apply,smul_eq_mul,← mean_mul]
  congr 1
  funext t
  ring

def data : ScalarData V where
  W := ⟨F.X ∘ L.φ,L.large⟩
  grows := F.grows.comp L.mono.tendsto_atTop
  a := F.a
  pos := F.pos
  small := F.small
  B := F.B
  scale := F.scale
  seed := F.seed
  member := F.member
  v := F.restrict L
  bounded x hx n := F.bounded x hx (L.φ n)
  short x hx ε he := L.mono.tendsto_atTop.eventually (F.short x hx ε he)
  stride x hx ε he := L.mono.tendsto_atTop.eventually (F.stride x hx ε he)
  gram_limit := F.gram_limit L
  ordinary := F.sign_limit L
  slice x hx j := L.limit x hx x hx (.inl (some j))
  normR x hx j := by
    obtain ⟨c,h⟩ := L.limit x hx x hx (.inr (some (some j)))
    exact ⟨c,h.congr fun _ => restricted_eq _ _ _ _⟩
  joint x hx y hy := L.limit x hx y hy (.inr none)

def chosen : F.Limits := F.extract.some

theorem clips (h : ∀ y, ∃ w ∈ F.B, F.v w = fun n t => unitClip (F.v y n t)) :
    (F.data L).ClosedClips := by
  intro y
  obtain ⟨w,hw,he⟩ := h y
  refine ⟨w,hw,?_⟩
  funext n t
  exact congrFun (congrFun he (L.φ n)) t

end
end Liouville.Sample.Family
