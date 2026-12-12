import Liouville.LaunchFamily
import Liouville.LaunchPolynomial
import Liouville.LaunchInterval
import Liouville.LaunchMixture
namespace Liouville.Launch
open Finset Filter Topology Sliding Fit Tower Collision NilCatalog
noncomputable section
open scoped Classical
variable {I G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
  {M : Model P Γ} {U : Scales} {φ : ℕ → ℕ} {F : Set Row}
  {X H i q d j k : ℕ} {S Q : Finset ℕ} {p η δ : ℝ}

attribute [local instance] OrbitCharts.metric OrbitCharts.compact OrbitCharts.inhabitedY MalcevModel.group
variable {B : OrbitCharts} {m : MalcevModel B} {f : B.Y → ℝ} {K ε α : ℝ} {L : Finset (Test d)}

variable {D A N : ℕ} {C : ℝ} {w : ℕ → Phase G}
open Closure

theorem comparable_project (R : QuotientChart m A M) (hd : D ≤ A)
    (hb : ∀ a, box m.coord C a → box M.coord ε (R.π a))
    {a b : Pair} (ha : 0 < a.2) (hb' : 0 < b.2)
    (hw : ∀ t : ℝ, |(a.2:ℝ)*t/length H - site H a.1| ≤ 1 →
      |t-origin H p j| ≤ 200*span H p)
    {g h : ℝ → m.H}
    (hg : (w a.1).path = R.π ∘ g) (hh : (w b.1).path = R.π ∘ h)
    (hc : Comparable m D C (origin H p j) (span H p)
      (fun t => g (a.2*t)) (fun t => h (b.2*t))) :
    pairLaw M ε H w a b := by
  obtain ⟨e,γ,_,hγ,hl,he,hs⟩ := hc
  refine ⟨R.π ∘ e, ⟨hb',ha,R.π ∘ γ,⟨R.paths γ (promote hγ hd),?_⟩,?_⟩,
    fun t ht => hb _ (hs t (hw t ht))⟩
  · intro n
    change R.π (γ (1/((1:ℕ):ℝ)*n)) ∈ Γ
    simpa using R.lattice _ (hl n)
  rw [hg,hh]
  funext t
  change R.π (g (a.2*t)) = R.π (e t)*R.π (h (b.2*t))*R.π (γ t)
  dsimp only at he
  rw [he t,map_mul,map_mul]

def indicator (q r n : ℕ) : ℝ := if n%q = r then 1 else 0

theorem indicator_bound (q r n : ℕ) : |indicator q r n| ≤ 1 := by
  unfold indicator; split <;> norm_num

omit [Group G] in
theorem hit_scaled {r : ℕ} {a : Pair} {g : ℝ → m.H}
    (he : 0 < η) (hq : 0 < q) (hs : (span H p:ℝ) ≤ 10*(H*(1/(a.2:ℝ))))
    (hw : (w a.1).row = sample m f g) (hh : hit H q sign η w a r) :
    η/40/q * (span H p:ℝ) <
      |∑ n ∈ Ioc (a.1/a.2) ((a.1+H)/a.2),
        sign n*indicator q r n*sample m f (fun t => g (a.2*t)) n| := by
  apply lt_of_le_of_lt (b:=η/4*H*(1/(a.2:ℝ))/q)
  · apply (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ η/40/q)).trans_eq
    ring
  unfold hit at hh
  rw [hw] at hh
  simpa only [indicator, mul_ite,ite_mul,mul_one,mul_zero,zero_mul,sample,Nat.cast_mul] using hh
end
end Liouville.Launch
