import Liouville.LaunchStage
namespace Liouville.Launch
open Finset Filter Sliding Fit Tower Collision NilCatalog
noncomputable section
open scoped Classical
variable {G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
  {M : Model P Γ} {q d : ℕ} {η : ℝ}

private def pointChart : OrbitCharts where
  Y := Unit
  paths := ∅
  progression := by simp
  m := 1
  pos := one_pos
  d := 0
  r := 0
  C := 0
  nonneg := le_rfl
  value _ _ _ := ()
  represent := by simp
  regular := by simp

private def pointModel : MalcevModel pointChart where
  H := Unit
  dim := 0
  coord := ⟨fun _ => 0, fun _ => (), fun _ => Subsingleton.elim _ _,
    fun _ => Subsingleton.elim _ _⟩
  origin := rfl
  law i := Fin.elim0 i
  product _ _ i := Fin.elim0 i
  lattice := ⊤
  integral := by simp
  project _ := ()
  onto y := ⟨(),Subsingleton.elim (α:=Unit) _ _⟩
  quotient := by simp
  metric_bound := ⟨1,one_pos,by simp⟩
  degree := 0
  paths := by simp [pointChart]

/-- A test with empty path family pads an empty list, which can occur
when there are no nonzero horizontal characters. -/
def emptyTest (hd : 0 < d) : Test d :=
  ⟨pointChart,pointModel,hd,0,le_rfl,1,one_pos,1,one_pos⟩

theorem guarding (hd : 0 < d) {W : Set (Phase G)}
    (h : HorizontalTests M W d q η) (U : Scales) :
    ∃ T : ℕ → Test d, ∀ (φ : ℕ → ℕ) (S : ℕ → Finset ℕ),
      Tendsto φ atTop atTop → Clean T U φ S → Guard M W U φ S q η := by
  let I := {a : Fin M.h → ℤ // a ≠ 0} × ℕ × ℕ
  choose N L law using fun v : I => h v.1 v.1.2 v.2.1 v.2.2
  let Z := (⋃ v : I, (L v : Set (Test d))) ∪ {emptyTest hd}
  have hZ : Z.Countable := (Set.countable_iUnion (fun v => (L v).countable_toSet)).union
    (Set.countable_singleton _)
  obtain ⟨T,hT⟩ := hZ.exists_eq_range ⟨emptyTest hd,Or.inr rfl⟩
  refine ⟨T,?_⟩
  intro φ S ht clean a ha b C
  let v : I := (⟨a,ha⟩,b,⌈C⌉₊)
  have no : ∀ᶠ i in atTop, ∀ t ∈ L v, ∀ x ∈ S i, ¬ mismatch t sign x (U.H (φ i)) := by
    apply (eventually_all_finset _).mpr
    intro t hmem
    have ht' : t ∈ Set.range T := by
      rw [← hT]
      exact Or.inl (Set.mem_iUnion.mpr ⟨v,hmem⟩)
    obtain ⟨j,rfl⟩ := ht'
    filter_upwards [eventually_ge_atTop j] with i hj x hx
    rintro ⟨g,hg,u,w,hu,hw,hs⟩
    exact hs.not_ge (clean i x hx j hj g hg u w hu hw)
  filter_upwards [no,(U.long.comp ht).eventually (eventually_ge_atTop (N v))]
    with i hi hn x hx g hg y hread hsum
  have free := law v _ hn x g hg y hread hsum (fun t ht' => hi t ht' x hx)
  intro z hz hbad
  obtain ⟨f,r,hf,hr,he,hint,hb⟩ := hbad
  exact free z hz ⟨f,r,hf,hr,he,hint,fun t h => (hb t h).trans (Nat.le_ceil C)⟩

end
end Liouville.Launch
