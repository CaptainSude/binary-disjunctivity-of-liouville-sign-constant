import Liouville.ReturnProbe
import Liouville.ReturnTransport
import Liouville.NestedLaw
namespace Liouville
open Filter Topology Residues Fit
noncomputable section
attribute [local instance] Family.fi Family.di
variable {H E : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {C : CountModel H E} {D : Set H} {G : Generators C D} {v : H} {c : ℕ → H}

structure ReturnPlan (G : Generators C D) (c : ℕ → H) (w : ℕ → ℕ → Row) where
  m : ℕ
  tests : ℕ → ℕ → ℕ → Set Row
  S : ∀ a, Scheme G.X (tests a) m
  nested : NestedLaw S
  move : ∀ b : ℕ, ∃ K : ℝ, 0 ≤ K ∧ ∀ a, ∀ j ≥ a, ∀ d η N, ∀ᶠ n in atTop, ∀ f,
    Reach (insert (w j n) (tests a d n)) η N f →
    Nonempty (Transport (G.F.moduli n) (G.X n) (G.Y n) (2*(a+1)) f
      (G.v (c a) n) (G.v (c b) n) (tolerance a) (tolerance b) K m ((S a).tiles n))

def ReturnPlan.data {w : ℕ → ℕ → Row} (P : ReturnPlan G c w) (R : G.Comparisons v c)
    (near : ∀ j, ‖v-c j‖ < tolerance j) (square : ∀ n, G.Y n = G.X n ^ 2)
    (unit : ∀ j n t, |w j n t| ≤ 1)
    (close : ∀ j, Tendsto (fun n => meanOn (G.X n)
      (fun t => (G.v (c j) n t - w j n t)^2)) atTop (𝓝 0)) : ReturnData R := by
  let u := Classical.choose P.nested.sliding.cancellation.envelope
  have hu : Tendsto u atTop (𝓝 0) ∧ ∀ a, 0 < u a ∧ SmallAt P.S a (u a) :=
    Classical.choose_spec P.nested.sliding.cancellation.envelope
  refine ⟨fun a => 4*u a,by simpa using hu.1.const_mul 4,?_⟩
  intro b
  obtain ⟨K,hK,hm⟩ := P.move b
  refine ⟨K,hK,fun a => ?_⟩
  have hl : 0 < initialLoss a := by unfold initialLoss; positivity
  obtain ⟨j,hja,hj⟩ := probe_start a R square near w close hl
  obtain ⟨hp,hs⟩ := hu.2 a
  obtain ⟨d,η,N,hf⟩ := (P.S a).joint_fit (pow_pos hp P.m) (by positivity : 0 < initialLoss a / 8)
  filter_upwards [hj,hs,hf,hm a j hja d η N] with n hn hn' hfit ht
  obtain ⟨f,hr,hscore,hres⟩ := hfit _ (unit j n)
  obtain ⟨A⟩ := ht f hr
  exact ⟨A.grid (P.S a).order hp hl.le hr.bound (hn f hr.bound hscore) hn' hres⟩

end
end Liouville
