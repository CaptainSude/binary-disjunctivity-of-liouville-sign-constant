import Liouville.NilCatalogInputs
namespace Liouville.NilCatalog
open Finset Filter Residues Residues.Cyclic Generated Fit Sliding Interval Subgrid
noncomputable section
attribute [local instance] OrbitCharts.metric OrbitCharts.compact OrbitCharts.inhabitedY


/-- Multiply a fixed observable on any polynomial path by any bounded
periodic real weight. The weight is allowed to depend on the interval. -/
def masked (A : OrbitCharts) (f : A.Y → ℝ) (q : ℕ) : Set Row :=
  {g | ∃ p ∈ A.paths, ∃ w : Row, (∀ i, |w i| ≤ 1) ∧
    (∀ i j, i % q = j % q → w i = w j) ∧ g = (f ∘ p) * w}

def MaskedStep :=
  ∀ (A : OrbitCharts) (m : MalcevModel A) (K : ℝ), 0 ≤ K →
    ∀ f : A.Y → ℝ, Observable K f → 0 < m.dim → ∀ q : ℕ, 0 < q →
    (∀ (B : OrbitCharts) (n : MalcevModel B), n.dim < m.dim →
      ∀ C : ℝ, 0 ≤ C → ∀ g : B.Y → ℝ, Observable C g →
        ∀ r : ℕ, 0 < r → Few (masked B g r)) →
    LatticeSieveStep (masked A f q)

def maskedFamily (A : OrbitCharts) (K : ℝ) (q : ℕ) : Set Row :=
  {g | ∃ f, Observable K f ∧ g ∈ masked A f q}

theorem masked_bound {A : OrbitCharts} {K : ℝ} {f : A.Y → ℝ} (hf : Observable K f)
    {q : ℕ} {g : Row} (hg : g ∈ masked A f q) (i : ℕ) : |g i| ≤ 1 := by
  obtain ⟨p,_,w,hw,_,rfl⟩ := hg
  rw [Pi.mul_apply,abs_mul]
  exact mul_le_one₀ (hf.1 _) (abs_nonneg _) (hw i)

theorem fixed_subset_masked (A : OrbitCharts) (f : A.Y → ℝ) (q : ℕ) :
    fixedRows A f ⊆ masked A f q := by
  rintro _ ⟨p,hp,rfl⟩
  exact ⟨p,hp,1,fun _ => by simp,fun _ _ _ => rfl,(mul_one _).symm⟩

theorem few_masked_observables (A : OrbitCharts) {K : ℝ} (hk : 0 ≤ K) (q : ℕ)
    (h : ∀ f, Observable K f → Few (masked A f q)) : Few (maskedFamily A K q) := by
  apply Few.cover
  intro ε he
  obtain ⟨L,hl,F,hF,ha⟩ := observation_net (Y := A.Y) hk he
  refine ⟨L,hl,fun j => masked A (F j) q,fun j => h _ (hF j),?_⟩
  rintro _ ⟨f,hf,p,hp,w,hw,hper,rfl⟩
  obtain ⟨j,hj⟩ := ha f hf
  refine ⟨j,_,⟨p,hp,w,hw,hper,rfl⟩,fun i => ?_⟩
  rw [Pi.mul_apply,Pi.mul_apply,← sub_mul,abs_mul,abs_sub_comm]
  exact (mul_le_of_le_one_right (abs_nonneg _) (hw i)).trans (hj _)

theorem few_masked_lower {d : ℕ}
    (ih : ∀ (B : OrbitCharts) (n : MalcevModel B), n.dim < d →
      ∀ C : ℝ, 0 ≤ C → ∀ g : B.Y → ℝ, Observable C g →
        ∀ r : ℕ, 0 < r → Few (masked B g r))
    (B : OrbitCharts) (n : MalcevModel B) (hn : n.dim < d)
    (C : ℝ) (hc : 0 ≤ C) (r : ℕ) (hr : 0 < r) : Few (maskedFamily B C r) :=
  few_masked_observables B hc r fun g hg => ih B n hn C hc g hg r hr

/-- Any subfamily can be used in the induction, including the original
unweighted family. The existing seed rows remain valid in a larger family. -/
theorem restrict_step {F G : Set Row} (h : LatticeSieveStep G) (hs : F ⊆ G) :
    LatticeSieveStep F := by
  refine ⟨fun f hf => h.1 f (hs hf),?_⟩
  intro A η δ he hd
  obtain ⟨bad,hr,hg⟩ := h.2 A η δ he hd
  refine ⟨bad,hr,?_⟩
  intro φ S ht hm hb hw _
  have hm' (n) : Many A G η δ (φ n) (S n) := by
    obtain ⟨hp,hc,hh⟩ := hm n
    refine ⟨hp,hc,?_⟩
    intro x hx
    obtain ⟨f,hf,hu⟩ := hh x hx
    exact ⟨f,hs hf,hu⟩
  have hw' : Sieve.WholeSeeded G A φ S η := by
    intro b hp hu
    obtain ⟨a,ha,hl,ht'⟩ := hw b hp hu
    refine ⟨a,ha,hl,?_⟩
    filter_upwards [ht'] with i hi
    obtain ⟨D,hx,hh,hmenu,hchosen,hrow,hrest⟩ := hi
    exact ⟨D,hx,hh,hmenu,hchosen,fun x hx => hs (hrow x hx),hrest⟩
  exact hg φ S ht hm' hb hw' (Spectrum.ready ht hw')

def maskedLevel (d : ℕ) (F : Set Row) :=
  ∃ (A : OrbitCharts) (m : MalcevModel A) (K : ℝ) (f : A.Y → ℝ) (q : ℕ),
    m.dim = d ∧ 0 ≤ K ∧ Observable K f ∧ 0 < q ∧ F ⊆ masked A f q

theorem masked_base {F : Set Row} (h : maskedLevel 0 F) :
    ∃ q, 0 < q ∧ PeriodicRows q F := by
  obtain ⟨A,m,K,f,q,hd,hk,hf,hq,hs⟩ := h
  refine ⟨q,hq,?_⟩
  intro g hg
  refine ⟨masked_bound hf (hs hg),?_⟩
  obtain ⟨p,hp,w,_,hper,rfl⟩ := hs hg
  have hu := base (F := fixedRows A f) ⟨A,m,K,f,hd,hk,hf,rfl⟩ _ ⟨p,hp,rfl⟩
  intro i j hij
  rw [Pi.mul_apply,Pi.mul_apply,hper i j hij,hu.2 i j ((Nat.mod_one i).trans (Nat.mod_one j).symm)]

theorem MaskedStep.induction (h : MaskedStep) : LatticeSieveInduction maskedLevel := by
  refine ⟨fun _ hf => masked_base hf,?_⟩
  rintro d ih _ ⟨A,m,K,f,q,hd,hk,hf,hq,hs⟩
  apply restrict_step _ hs
  apply h A m K hk f hf (by omega) q hq
  intro B n hn C hc g hg r hr
  exact ih n.dim (by omega) _ ⟨B,n,C,g,r,rfl,hc,hg,hr,Set.Subset.rfl⟩

theorem masked_cover {A : OrbitCharts} (m : MalcevModel A) {K : ℝ} (hk : 0 ≤ K) :
    ChartCover maskedLevel (A.sequences hk) := by
  intro ε he
  exact ⟨1,one_pos,fun _ => A,fun _ => K,fun _ => hk,
    fun _ f hf => ⟨m.dim,A,m,K,f,1,rfl,hk,hf,one_pos,fixed_subset_masked A f 1⟩,
    fun f hf => ⟨0,f,hf,fun i => by simpa using he.le⟩⟩

theorem masked_catalogs (h : ComplexityInput) (hl : LeibmanInput) (hs : MaskedStep) :
    LatticeSieveCatalogs (ChartClass Malcev) := by
  intro O ho n
  obtain ⟨A,ha,K,hk,rfl⟩ := ho
  obtain ⟨D,k,c,hu,hf,h₁,h₂,h₃,h₄⟩ := h A ha K hk
  exact ⟨D.catalog,k,D.compatible (by omega) hf h₁ h₂ h₃ h₄ n,
    D.ambient hl k,D.ambient hl 0,fun d =>
      ⟨maskedLevel,hs.induction,masked_cover (D.M d) (D.pos d)⟩⟩
end
end Liouville.NilCatalog
