import Liouville.LaunchStage
namespace Liouville.Launch
open Finset Filter Topology Sliding Fit Tower Collision NilCatalog
noncomputable section
open scoped Classical
variable {G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
  {M : Model P Γ} {U : Scales} {φ : ℕ → ℕ}
  {q : ℕ} {η : ℝ} {W : Set (Phase G)}

/-- A single shifted tail handles all finite conditions on the graph.
The exclusions are eventual separately for each character. -/
theorem assemble {S Q : ℕ → Finset ℕ} {p : ℕ → ℝ} {τ ε : ℝ}
    (ht : Tendsto φ atTop atTop) (he : 0 < η) (hq : 0 < q) (hep : 0 ≤ ε)
    (htau : 0 < τ) (C : Coeff.Chart M) (hs : Shape C W)
    (hg : Guard M W U φ S q η)
    (hy : Tendsto (fun i => (height (U.X (φ i)) (U.H (φ i)):ℝ)) atTop atTop)
    (hb : Spectrum.Bands (fun i => (height (U.X (φ i)) (U.H (φ i)):ℝ)) p Q)
    (hr : ∀ᶠ i in atTop, let X := U.X (φ i); let H := U.H (φ i)
      (p i)^3 ≤ height X H ∧ (p i)^10 ≤ length H ∧
      (height X H:ℝ)*H ≤ X ∧ (X:ℝ) ≤ 100*height X H*H ∧
      Nonempty (Stage M W q η ε τ X H (p i) (S i) (Q i))) :
    Initial U φ := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hr
  let σ (i : ℕ) := i + N
  have hσ : Tendsto σ atTop atTop := tendsto_add_atTop_nat N
  let X (i) := U.X (φ (σ i))
  let H (i) := U.H (φ (σ i))
  have h (i : ℕ) := hN (σ i) (Nat.le_add_left N i)
  let T (i) : Stage M W q η ε τ (X i) (H i) (p (σ i)) (S (σ i)) (Q (σ i)) :=
    Classical.choice (h i).2.2.2.2
  have free (a : Fin M.h → ℤ) (ha : a ≠ 0) (b : ℕ) (D : ℝ) :
      ∀ᶠ i in atTop, ∀ x ∈ (T i).graph.D.vertices, ∀ r : Polynomial ℝ,
        (∀ t, M.Z.FormValue ((T i).graph.D.path x) a t = r.eval t) →
        ¬ Horizontal r (Priming.window x (length (H i))) b D := by
    filter_upwards [hσ.eventually (hg a ha b D)] with i hi x hx
    rw [(T i).graph.vertices] at hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    rw [(T i).graph.path,label_site (T i).hp]
    obtain ⟨y,hy,hc⟩ := (T i).corr u hu
    exact hi u ((T i).sub hu) _ ((T i).adm _ hu) y hy hc
  have hreg (b : ℕ) : ∀ᶠ i in atTop, ∀ x ∈ (T i).graph.D.vertices,
      M.Z.Aperiodic ((T i).graph.D.path x) M.N b x (length (H i)) := by
    have hf := (eventually_all_finset (M.Z.tests b)).mpr fun a ha =>
      free a (mem_erase.mp ha).1 M.N b
    filter_upwards [hf] with i hi x hx a ha
    exact hi a ha x hx
  let A : M.Sequence (Pair × Pair) :=
    { D := fun i => (T i).graph.D
      Y := fun i => height (X i) (H i)
      Q := Q ∘ σ
      p := p ∘ σ
      L := fun i => length (H i)
      ε := ε
      δ := τ
      ep := hep
      dp := htau
      grows := hy.comp hσ
      bands := ⟨hb.1.comp hσ,fun d => hσ.eventually (hb.2.1 d),hσ.eventually hb.2.2⟩
      slow := Eventually.of_forall fun i => (h i).1
      long := Eventually.of_forall fun i => (h i).2.1
      sites := fun i => (T i).graph.region
      range := fun i => (T i).graph.range
      density := fun i => (T i).density
      regular := hreg }
  have ha : Tile.Aligned A :=
    Eventually.of_forall fun i => ⟨size (X i) (H i),(T i).graph.scale.1,
      (T i).graph.scale.2,(T i).graph.size,(T i).graph.loc,(T i).graph.aligned⟩
  refine ⟨G,Pair × Pair,inferInstance,P,Γ,M,A,C,ha,?_⟩
  rcases hs with hs|⟨F,hF⟩
  · exact Or.inl ⟨free,hs⟩
  refine Or.inr ⟨σ,F,η/2,q,hq,hσ,half_pos he,?_⟩
  filter_upwards [(U.long.comp (ht.comp hσ)).eventually (eventually_gt_atTop 0)] with i hH
  have hlabel (x : ℕ) : Tile.label A i (site (H i) x) = x :=
    label_site (T i).hp x
  have hsp : (A.D i).vertices.image (Tile.label A i) = (T i).T := by
    change (T i).graph.D.vertices.image (Tile.label A i) = _
    rw [(T i).graph.vertices,image_image]
    simpa only [Function.comp_def,hlabel] using (image_id (s:=(T i).T))
  refine ⟨hsp.symm ▸ (T i).spaced,(h i).2.2.1,(h i).2.2.2.1,?_⟩
  intro x hx
  change x ∈ (T i).graph.D.vertices at hx
  rw [(T i).graph.vertices] at hx
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  rw [hlabel]
  have hp : 0 < H i := hH
  have hl : 0 < length (H i) := by unfold length; positivity
  refine ⟨mul_div_cancel₀ _ hl.ne',?_⟩
  change Tile.strong M ((T i).graph.D.path _) F (η/2) u (H i) hq
  rw [(T i).graph.path,label_site hp]
  obtain ⟨y,⟨g,hg,hy⟩,hc⟩ := (T i).corr u hu
  refine ⟨fun j => g j.val,fun _ => hg _,?_⟩
  have hlow : η/2*H i < η*H i :=
    mul_lt_mul_of_pos_right (half_lt_self he) (Nat.cast_pos.mpr hp)
  apply (hlow.trans_le hc).trans_eq
  apply congrArg abs
  apply congrArg (localSum (H i) u)
  funext j
  rw [hy,hF _ ((T i).adm _ hu)]
  rfl

end
end Liouville.Launch
