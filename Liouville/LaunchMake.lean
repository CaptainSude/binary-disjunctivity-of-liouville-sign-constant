import Liouville.LaunchCompare
import Liouville.LaunchHorizontal
namespace Liouville.Launch
open Finset Filter Topology Sliding Fit Tower Collision NilCatalog
noncomputable section
open scoped Classical
variable {I G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
  {M : Model P Γ} {U : Scales} {φ : ℕ → ℕ} {F : Set Row}
  {X H i q d j k : ℕ} {S Q : Finset ℕ} {p η δ : ℝ}

attribute [local instance] OrbitCharts.metric OrbitCharts.compact OrbitCharts.inhabitedY MalcevModel.group
variable {B : OrbitCharts} {m : MalcevModel B} {f : B.Y → ℝ} {K ε α : ℝ} {L : Finset (Test d)}

variable {A : ℕ}

theorem shape (R : QuotientChart m A M) (hk : 0 ≤ K) (hf : Observable K f) :
    Shape R.C (family R f) := by
  rcases R.cases with h|⟨F,hF⟩
  · exact Or.inl h
  have hc : Continuous f := (LipschitzWith.of_dist_le_mul
    (K := ⟨K,hk⟩) (f:=f) (fun x y => by rw [Real.dist_eq]; exact hf.2 x y)).continuous
  refine Or.inr ⟨(⟨f,hc⟩ : C(B.Y,ℝ)).comp F,?_⟩
  rintro w ⟨g,_,hp,hr⟩ n
  rw [hr,hp]
  exact congrArg f (hF (g n))

theorem make (cs : ChartInput) (fac : FactorInput) (sv : SieveInput)
    (hk : 0 ≤ K) (hf : Observable K f) (hd : 0 < m.dim) (he : 0 < η) (hq : 0 < q) :
    ∃ (G : Type) (_ : Group G) (P : Subgroup (ℝ → G)) (Γ : Subgroup G)
      (M : Model P Γ), Nonempty (Scheme M (masked B f q) m.dim q η) := by
  obtain ⟨k,N,D,C,δ,l,L,hk',hδ,large⟩ :=
    sv B m K f hk hf hd (η/40/q) (by positivity)
  obtain ⟨G,inst,P,Γ,M,⟨R⟩⟩ := cs B m hd (max m.degree D)
  obtain ⟨ε,hε,hb⟩ := R.bounded C
  refine ⟨G,inst,P,Γ,M,⟨⟨R.C,family R f,?_,?_,shape R hk hf,horizontal R fac hk hf he hq,
    ε,k,N,budget L l δ hδ hq,hε,hk',?_⟩⟩⟩
  · rintro w ⟨g,hg,hp,_⟩
    rw [hp]
    exact R.paths _ (promote hg (le_max_left _ _))
  · intro y hy x
    obtain ⟨g,hg,v,hv,hy'⟩ := present (m:=m) x hq hy
    exact ⟨⟨R.π ∘ g, sample m f g⟩,⟨g,hg,rfl,rfl⟩,v,hv,hy'⟩
  intro H p hp hs hn w j r t ht hw hu
  let u (n : ℕ) := sign n*indicator q r n
  have hunit (n : ℕ) : |u n| ≤ 1 := by
    rw [show u n = _ from rfl,abs_mul,Residues.sign_abs,one_mul]
    exact indicator_bound _ _ _
  have paths (a : Pair) (ha : a ∈ t) : w a.1 ∈ family R f := (hw a ha).2.2.2.1
  unfold family at paths
  simp only [Set.mem_setOf_eq] at paths
  choose! g hg hpath hrow using paths
  let e (a : Pair) := fun s : ℝ => g a (a.2*s)
  have pos (a) (ha : a ∈ t) : 0 < a.2 := by
    exact_mod_cast hp.trans_le (hw a ha).1
  have locate (a) (ha : a ∈ t) := interval hp (hw a ha).1 (hw a ha).2.1 hs (hw a ha).2.2.1
  specialize large _ hn (origin H p j) u hunit Pair t ht (fun a => a.1/a.2)
    (fun a => (a.1+H)/a.2) e (fun a ha =>
      ⟨(locate a ha).1,(locate a ha).2.1,(locate a ha).2.2.1,dilated (hg a ha) _,
      hit_scaled he hq (locate a ha).2.2.2.1 (hrow a ha) (hw a ha).2.2.2.2⟩)
  rcases large with ⟨a,ha,b,hb',hab,hab',hba'⟩|⟨y,hy,hy'⟩
  · left
    have pair (x) (hx : x ∈ t) (y) (hy : y ∈ t)
        (hxy : y.2 < x.2) (hc : Comparable m D C (origin H p j) (span H p) (e x) (e y)) :
        legal M ε H p w x y :=
      ⟨(hw x hx).2.2.1.trans (hw y hy).2.2.1.symm,hxy,
        comparable_project R (le_max_right _ _) hb (pos x hx) (pos y hy)
          (locate x hx).2.2.2.2 (hpath x hx) (hpath y hy) hc⟩
    rcases lt_trichotomy a.2 b.2 with h|h|h
    · exact ⟨b,hb',a,ha,hab.symm,pair b hb' a ha h hba'⟩
    · exact (hab (hu a ha b hb' h)).elim
    exact ⟨a,ha,b,hb',hab,pair a ha b hb' h hab'⟩
  right
  exact detect (x:=origin H p j) hδ hq (indicator_bound q r)
    (fun i j hij => by unfold indicator; rw [hij]) hy hy'

end
end Liouville.Launch
