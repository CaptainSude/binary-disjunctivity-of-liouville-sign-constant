import Liouville.RationalAxis
namespace Liouville.Subgrid
open Finset
noncomputable section
variable {G H E : Type} [Group G] [Group H] [AddCommGroup E] [Module ℝ E]
    {k d m : ℕ} {S : System k G} {T : System k H} [TopologicalSpace G]
    {P : Layers S} {Q : Layers T} {logCoord : G → E} {ι : H →* G}

def EqualBoxInput (T : System k H) (logCoord : G → E) (ι : H →* G) :=
  ∀ η : ℝ, 0 < η → ∀ d₀ : ℕ, ∃ (B d : ℕ) (L : ℝ) (U : Fin B → RealCharacter T logCoord ι),
    d₀ ≤ d ∧ 1 ≤ L ∧
    ∀ φ ∈ T.tests, ∃ haar : ℝ, ∀ N : ℕ, 0 < N → ∀ g ∈ T.paths,
      η/4 < |boxMean N (fun n => φ (g n)) - haar| →
      ∃ i : Fin B, ∃ y : Multi k d → ℝ,
        (∀ n, (U i).χ (g n) = choosePoly y n) ∧
        ∀ a, 1 ≤ deg a → Near (y a) (L/(N:ℝ)^deg a)

def LocalLeibman (P : Layers S) (logCoord : G → E) :=
  ∀ {H : Type} [Group H] {T : System k H} (Q : Layers T) (ι : H →* G),
    Embedded P Q logCoord ι → EqualBoxInput T logCoord ι

theorem IntegralAxis.degree (A : IntegralAxis Q ι) (h : Embedded P Q logCoord ι)
    (hd : P.group (d+1) = ⊥) : A.rank ≤ d := by
  by_contra! hr
  have he := P.decreasing hr ((h.layer _ _).mp (A.along 1))
  rw [hd,Subgroup.mem_bot] at he
  have hz : A.D.line 1 = 1 := h.injective (by rw [map_one,he])
  have hχ := A.D.section_eq 1
  rw [hz,A.D.zero] at hχ
  exact zero_ne_one hχ

def IntegralAxis.uniform (A : IntegralAxis Q ι) {C : ℝ} (hr : A.rank ≤ d)
    (hm : A.period ∣ m) (hc : A.C ≤ C) : AxisData Q d m C where
  D := A.D
  rank := A.rank
  degree := hr
  along := A.along
  vanishes := A.vanishes
  period := by
    obtain ⟨a,rfl⟩ := hm
    rw [Nat.cast_mul]
    simpa only [Int.cast_natCast] using A.D.multiples T.lattice A.period
      (by simpa using A.lattice) (a:ℤ)
  lip := fun φ hφ t u w =>
    (A.lip φ hφ t u w).trans (mul_le_mul_of_nonneg_right hc (abs_nonneg _))

theorem Embedded.menu (h : Embedded P Q logCoord ι) (hP : RationalLayers P logCoord)
    (hL : EqualBoxInput T logCoord ι) {η : ℝ} (he : 0 < η) :
    ∃ (B d m : ℕ) (L C : ℝ) (A : Fin B → AxisData Q d m C),
      0 < m ∧ 1 ≤ L ∧ 0 ≤ C ∧ EqualSide (fun i => (A i).horizontal) η L ∧
      ∀ i, LinearCharacter logCoord ι (A i).D ∧
        (∀ x ∈ T.lattice, ∃ z : ℤ, (A i).D.χ x = z) ∧
        Continuous (fun t => ι ((A i).D.line t)) := by
  obtain ⟨d₀,hd₀⟩ := hP.finite
  obtain ⟨B,d,L,U,hd,hl,hs⟩ := hL η he d₀
  choose V hv using fun i => h.axis hP (U i)
  let m := ∏ i, (V i).period
  let C := ∑ i, (V i).C
  have hm : 0 < m := prod_pos fun i _ => (V i).pos
  have hc : 0 ≤ C := sum_nonneg fun i _ => (V i).nonneg
  let A : Fin B → AxisData Q d m C := fun i => (V i).uniform
    (((V i).degree h hd₀).trans hd) (dvd_prod_of_mem _ (mem_univ i))
    (single_le_sum (f := fun j => (V j).C) (fun j _ => (V j).nonneg) (mem_univ i))
  refine ⟨B,d,m,L,C,A,hm,hl,hc,?_,fun i => ?_⟩
  · intro φ hφ
    obtain ⟨haar,hh⟩ := hs φ hφ
    refine ⟨haar,fun N hn g hg hx => ?_⟩
    obtain ⟨i,y,hy,hb⟩ := hh N hn g hg hx
    refine ⟨i,y,fun n => ?_,hb⟩
    change (V i).D.χ (g n) = _
    rw [hv i,hy]
  refine ⟨?_,?_,(V i).continuous⟩
  · change ∃ L : E →ₗ[ℝ] ℝ, ∀ x, L (logCoord (ι x)) = (V i).D.χ x
    rw [hv i]
    exact (U i).linear
  change ∀ x ∈ T.lattice, ∃ z : ℤ, (V i).D.χ x = z
  rw [hv i]
  exact (U i).integral

end
end Liouville.Subgrid
