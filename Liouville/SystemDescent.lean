import Liouville.KernelLift
namespace Liouville.Interval
open Finset
noncomputable section
variable {k : ℕ} {I : Type} [Fintype I] {V : I → Set (BoxTest k)}

theorem UniformGrid.finite (hv : ∀ i, UniformGrid (V i)) :
    UniformGrid (⋃ i, V i) := by
  classical
  intro δ hd
  choose B R hs using fun i => hv i δ hd
  refine ⟨univ.sup B,univ.sup R,fun Y N hy hn F hf => ?_⟩
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hf
  obtain ⟨bad,hb,hg⟩ := hs i Y N hy
    ((Nat.mul_le_mul_right _ (le_sup (f := R) (mem_univ i))).trans hn) F hi
  exact ⟨bad,hb.trans (le_sup (f := B) (mem_univ i)),hg⟩

theorem UniformGrid.mono {U W : Set (BoxTest k)} (hw : UniformGrid W) (hs : U ⊆ W) :
    UniformGrid U := by
  intro δ hd
  obtain ⟨B,R,h⟩ := hw δ hd
  exact ⟨B,R,fun Y N hy hn F hf => h Y N hy hn F (hs hf)⟩

theorem Freezes.mono {U W : Set (BoxTest k)} {m J N : ℕ} {ε : ℝ} {F : BoxTest k}
    (h : Freezes U m J N ε F) (hs : U ⊆ W) : Freezes W m J N ε F := by
  intro H hh hl a ha
  obtain ⟨G,hg,he⟩ := h H hh hl a ha
  exact ⟨G,hs hg,he⟩

end
end Liouville.Interval

namespace Liouville.Subgrid
open Interval
noncomputable section
variable {k : ℕ} {G : Type} [Group G]

def LeibmanList (S : System k G) {B d m : ℕ} {C : ℝ}
    (U : Fin B → Horizontal S d m C) (η L : ℝ) :=
  ∀ N : ℕ, 0 < N → ∀ g ∈ S.paths, ∀ φ ∈ S.tests,
    ∃ (haar : ℝ) (coeff : Fin B → Index k d → ℝ),
      CharacterInput N (fun n => φ (g n)) η L haar coeff ∧
      ∀ i, (U i).Reads g (coeff i)

def Descent (k : ℕ) : ℕ → ∀ {G : Type} [Group G], System k G → Prop
  | 0, G, _, _ => Subsingleton G
  | n+1, _, _, S => ∀ η : ℝ, 0 < η →
      ∃ (B d m : ℕ) (L C : ℝ) (U : Fin B → Horizontal S d m C),
        0 < m ∧ 1 ≤ L ∧ 0 ≤ C ∧ LeibmanList S U η L ∧
        ∀ i, Descent k n (S.lower (U i).D m)

theorem prepare_lower {S : System k G} {B d m : ℕ} {C L η ε : ℝ}
    {U : Fin B → Horizontal S d m C} (hm : 0 < m) (hl : 1 ≤ L)
    (hc : 0 ≤ C) (he : 0 < ε) (h : LeibmanList S U η L) :
    ∃ J : ℕ, ∀ N : ℕ, 0 < N → ∀ F ∈ S.family,
      ∃ (haar : ℝ) (coeff : Fin B → Index k d → ℝ),
        CharacterInput N F η L haar coeff ∧ ∀ i, SplitAt N L (coeff i) →
          Freezes (⋃ j, (S.lower (U j).D m).family) m J N ε F := by
  let A := allowance k d L*(scale k d)^(k*d)
  let Z := C*Fintype.card (Index k d)*A*(k*d:ℕ)
  obtain ⟨J,hJ⟩ := exists_nat_gt (max 0 (Z/ε))
  have hj : 0 < (J:ℝ) := (le_max_left _ _).trans_lt hJ
  have hcost : C*(Fintype.card (Index k d)*(A*((1/(J:ℝ))*(k*d:ℕ)))) ≤ ε := by
    have hz := (div_lt_iff₀ he).mp ((le_max_right _ _).trans_lt hJ)
    apply le_of_mul_le_mul_right _ hj
    convert hz.le using 1
    · unfold Z
      field_simp
    · ring
  refine ⟨J,fun N hn F hf => ?_⟩
  obtain ⟨g,hg,φ,hφ,rfl⟩ := hf
  obtain ⟨haar,coeff,hχ,hr⟩ := h N hn g hg φ hφ
  refine ⟨haar,coeff,hχ,fun i hs => ?_⟩
  exact ((U i).freeze_split hm hn (by exact_mod_cast hj) hc hl hg hφ (hr i) hs hcost).mono
    (Set.subset_iUnion (fun j => (S.lower (U j).D m).family) i)

end
noncomputable section

theorem Descent.uniform {G : Type} [Group G] {d n : ℕ} {S : System (d+1) G} (h : Descent (d+1) n S) :
    UniformGrid S.family := by
  induction n generalizing G with
  | zero =>
    have hsub : Subsingleton G := h
    apply Stage.uniform (n := 0)
    rw [Stage]
    intro F hf
    obtain ⟨g,hg,φ,hφ,rfl⟩ := hf
    exact ⟨φ 1,S.bounded _ hφ _,fun x => congrArg φ (hsub.elim _ _)⟩
  | succ n ih =>
    rw [Descent] at h
    intro δ hd
    let η := δ/2
    let τ := δ/(4*2^(d+1))
    let ε := τ/(2^(d+1)+1)
    have hη : 0 < η := half_pos hd
    have ht : 0 < τ := by unfold τ; positivity
    have he : 0 < ε := by unfold ε; positivity
    have hcost : ((2:ℝ)^(d+1)+1)*ε ≤ τ := by
      unfold ε
      rw [mul_div_cancel₀ _ (by positivity)]
    obtain ⟨B,D,m,L,C,U,hm,hl,hc,hw,hchild⟩ := h η hη
    obtain ⟨J,hF⟩ := prepare_lower hm hl hc he hw
    have hv := UniformGrid.finite (V := fun i => (S.lower (U i).D m).family)
      (fun i => ih (hchild i))
    obtain ⟨R,hr⟩ := threshold (d+1) D L hη
    obtain ⟨B',R',hh⟩ := freeze_uniform hv hm ht he.le hcost J
    refine ⟨max B B',max R R',fun Y N hy hn F hf => ?_⟩
    have ha := hr Y N hy ((Nat.mul_le_mul_right _ (le_max_left R R')).trans hn)
    obtain ⟨haar,coeff,hχ,hfr⟩ := hF N (lt_of_lt_of_le (by omega) ha.1) F hf
    rcases alternatives ha hy hη hl (S.unit F hf) hχ with ⟨i,hi⟩|⟨bad,hb,hg⟩
    · obtain ⟨bad,hb,hg⟩ := hh Y N hy ((Nat.mul_le_mul_right _ (le_max_right R R')).trans hn)
        F (S.unit F hf) (hfr i hi)
      have hδ : 2*(2*τ)*2^(d+1) = δ := by unfold τ; field_simp; ring
      rw [hδ] at hg
      exact ⟨bad,hb.trans (le_max_right _ _),hg⟩
    have hδ : 2*η = δ := by unfold η; ring
    rw [hδ] at hg
    exact ⟨bad,hb.trans (le_max_left _ _),hg⟩

end
end Liouville.Subgrid
