import Liouville.CoefficientMesh
namespace Liouville
open Metric
noncomputable section
variable {Y : Type} [MetricSpace Y] [CompactSpace Y] [Nonempty Y]

theorem compact_points {δ : ℝ} (hd : 0 < δ) :
    ∃ N : ℕ, 0 < N ∧ ∃ p : Fin N → Y, ∀ x : Y, ∃ i, dist x (p i) < δ := by
  obtain ⟨s,_,hs,hc⟩ := (isCompact_univ (X := Y)).finite_cover_balls hd
  have h (x : Y) : ∃ i : s, dist x i.val < δ := by
    obtain ⟨y,hy,hb⟩ := Set.mem_iUnion₂.mp (hc (Set.mem_univ x))
    exact ⟨⟨y,hy⟩,hb⟩
  letI := hs.fintype
  letI : Nonempty s := ⟨(h (Classical.arbitrary Y)).choose⟩
  let e := Fintype.equivFin s
  refine ⟨_,Fintype.card_pos,fun i => (e.symm i).val,fun x => ?_⟩
  obtain ⟨i,hi⟩ := h x
  exact ⟨e i,by simpa using hi⟩

def Observable (K : ℝ) (f : Y → ℝ) :=
  (∀ x, |f x| ≤ 1) ∧ ∀ x y, |f x-f y| ≤ K*dist x y

theorem observation_net {K ε : ℝ} (hk : 0 ≤ K) (he : 0 < ε) :
    ∃ L : ℕ, 0 < L ∧ ∃ F : Fin L → Y → ℝ, (∀ l, Observable K (F l)) ∧
      ∀ f : Y → ℝ, Observable K f → ∃ l, ∀ x, |F l x-f x| ≤ ε := by
  classical
  let δ := ε/(2*(K+1))
  have hd : 0 < δ := by unfold δ; positivity
  have eq : δ*(2*(K+1)) = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨N,hN,p,hp⟩ := compact_points (Y := Y) hd
  let I := Set.Icc (-1:ℝ) 1
  haveI : Nonempty I := ⟨⟨0,by constructor <;> norm_num⟩⟩
  haveI : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨M,hM,q,hq⟩ := compact_points (Y := I) hd
  let Z := Fin N → Fin M
  haveI : Nonempty (Fin M) := ⟨⟨0,hM⟩⟩
  let fits (z : Z) (f : Y → ℝ) := ∀ i, |f (p i)-(q (z i)).val| < δ
  have select (z : Z) : ∃ f : Y → ℝ, Observable K f ∧
      ((∃ g, Observable K g ∧ fits z g) → fits z f) := by
    by_cases h : ∃ g, Observable K g ∧ fits z g
    · exact ⟨_,h.choose_spec.1,fun _ => h.choose_spec.2⟩
    exact ⟨fun _ => 0,⟨by simp,fun x y => by simp; positivity⟩,fun he => (h he).elim⟩
  choose F hF hfit using select
  let e := Fintype.equivFin Z
  refine ⟨Fintype.card Z,Fintype.card_pos,fun l => F (e.symm l),fun l => hF _,?_⟩
  intro f hf
  have approx (i : Fin N) : ∃ j, |f (p i)-(q j).val| < δ := by
    obtain ⟨j,hj⟩ := hq ⟨f (p i),abs_le.mp (hf.1 _)⟩
    exact ⟨j,by simpa only [Subtype.dist_eq,Real.dist_eq] using hj⟩
  choose z hz using approx
  have h₀ := hfit z ⟨f,hf,hz⟩
  refine ⟨e z,fun x => ?_⟩
  simp only [Equiv.symm_apply_apply]
  obtain ⟨i,hi⟩ := hp x
  have h₁ := ((hF z).2 x (p i)).trans (mul_le_mul_of_nonneg_left hi.le hk)
  have h₂ := (hf.2 x (p i)).trans (mul_le_mul_of_nonneg_left hi.le hk)
  have h₃ := abs_lt.mp (h₀ i)
  have h₄ := abs_lt.mp (hz i)
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith

end
end Liouville
