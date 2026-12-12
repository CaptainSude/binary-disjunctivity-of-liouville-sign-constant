import Liouville.TowerExpander
import Liouville.TowerHeightError
namespace Liouville.Tower
open Closure
open Finset Replicate ClusterPack
noncomputable section
open scoped Classical
variable {I G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
  {D : Network ℝ I G} {X : State D P Γ} {Pr : Finset ℕ}
  {p L ρ K β τ : ℝ} {J Y k l H N w d u n a B : ℕ}
  {coord : G → Fin w → ℝ}
variable {h z e b T c : ℕ} {ξ ε y : ℝ}
open Filter Topology Residues.Cyclic

namespace Model.Sequence
variable {M : Model P Γ} (A : M.Sequence I)

def Instance (K τ : ℝ) (i : ℕ) :=
  ∃ (bad : ℝ → Finset ℕ) (S : Scenario (screen (A.D i) bad) P Γ),
    S.Pr = A.Q i ∧ S.p = A.p i ∧ S.Y = A.Y i ∧ S.T = height (A.Y i) ∧
    S.L = 2 ∧ S.τ = τ ∧ S.K = K

theorem scenarios (pnt : PrimeAsymptotics) (hp : ExpansionInput) :
    ∃ K τ : ℝ, 0 < K ∧ 0 < τ ∧ ∀ᶠ i in atTop, A.Instance K τ i := by
  obtain ⟨K,v,hK,hv,he⟩ := A.expansion pnt hp
  have hd := A.dp
  let τ := min (2*K) (min (A.δ/4) ((A.δ^2/64)/(2*(2*K))))
  have ht : 0 < τ := by unfold τ; positivity
  have h₁ : τ ≤ A.δ/4 := (min_le_right _ _).trans (min_le_left _ _)
  have h₂ : 2*(2*K)*τ ≤ A.δ^2/64 :=
    (le_div_iff₀' (by positivity)).mp ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨C⟩ := M.constants A.ep (by positivity : 0 < 2*K) ht
  obtain ⟨c,r,hc,hu⟩ := C.enough (by positivity) ht
  refine ⟨2*K,τ,by positivity,ht,?_⟩
  filter_upwards [he,A.size,A.large C,A.regular C.b,A.abundant pnt r c,
    A.abundant pnt 0 (8*C.exclusions/A.δ),A.abundant pnt 0 1,
    A.grows.eventually (eventually_gt_atTop 0),height_error A.grows A.bands hv hK ht hc]
    with i hex hs hl hx hw hn hq hy hr
  rw [pow_zero,mul_one] at hn hq
  have hn' := (div_le_iff₀' hd).mp hn
  have hp := Nat.cast_pos.mp (zero_lt_one.trans_le hq)
  have hy' := Nat.cast_pos.mp hy
  have hg := (A.sites i).growth hy' hp hs hK
    (mul_nonneg hK.le (Real.rpow_nonneg (A.sites i).window.positive.le _)) hr.1 hex
  exact C.build (A.sites i) hl hx (by positivity) ht (min_le_left _ _) hd h₁ h₂
    hy' hp (by decide : 0 < 2) (fun q h => ((A.sites i).primes _ h).two_le)
    (height_pos _) hu (by exact_mod_cast hw) (A.density i) hn' hg (hr.2 _ (sq_nonneg _))
end Model.Sequence
end
end Liouville.Tower
