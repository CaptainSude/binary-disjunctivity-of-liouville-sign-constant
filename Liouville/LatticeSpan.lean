import Liouville.RationalLayersInput
namespace Liouville.Subgrid
noncomputable section
variable {G E : Type} [Group G] [AddCommGroup E] [Module ℝ E]
    {Γ A : Subgroup G} {f : G → E}

theorem RationalCut.linear_mem (ha : RationalCut Γ f A) {x y z : G}
    (hx : x ∈ A) (hy : y ∈ A) (a b : ℝ) (he : f z = a • f x - b • f y) : z ∈ A := by
  induction ha with
  | top => trivial
  | cut h L _ _ mem ih =>
    obtain ⟨hx,hx'⟩ := (mem x).mp hx
    obtain ⟨hy,hy'⟩ := (mem y).mp hy
    refine (mem z).mpr ⟨ih hx hy,?_⟩
    simp [he,hx',hy']

theorem remove_scalar {V : Submodule ℝ E} {v : E} {c : ℝ} (hc : c ≠ 0)
    (h : c • v ∈ V) : v ∈ V := by
  simpa [inv_smul_smul₀ hc] using V.smul_mem c⁻¹ h

def logSpan (f : G → E) (Γ A D : Subgroup G) :=
  Submodule.span ℝ (f '' {y | y ∈ A ∧ y ∈ D ∧ y ∈ Γ})

theorem RationalCut.span (ha : RationalCut Γ f A) (D : Subgroup G)
    (base : ∀ x ∈ D, f x ∈ logSpan f Γ ⊤ D)
    (clear : ∀ x ∈ D, x ∈ Γ → ∀ y ∈ D, y ∈ Γ → ∀ a b : ℤ,
      ∃ z ∈ D, z ∈ Γ ∧ ∃ c : ℝ, c ≠ 0 ∧ f z = c • ((a:ℝ) • f x - (b:ℝ) • f y))
    (x : G) (hx : x ∈ A) (hd : x ∈ D) : f x ∈ logSpan f Γ A D := by
  classical
  induction ha with
  | top => exact base x hd
  | @cut A B h L _ hint mem ih =>
    obtain ⟨hx,hzero⟩ := (mem x).mp hx
    have hs := ih hx
    by_cases hn : ∃ y ∈ A, y ∈ D ∧ y ∈ Γ ∧ L (f y) ≠ 0
    · obtain ⟨y,hy,hyd,hyg,hn⟩ := hn
      let F : E →ₗ[ℝ] E := L (f y) • LinearMap.id - L.smulRight (f y)
      have hm : logSpan f Γ A D ≤ (logSpan f Γ B D).comap F := by
        apply Submodule.span_le.mpr
        rintro _ ⟨u,⟨hu,hud,hug⟩,rfl⟩
        change L (f y) • f u - L (f u) • f y ∈ logSpan f Γ B D
        obtain ⟨a,ha⟩ := hint y hy hyg
        obtain ⟨b,hb⟩ := hint u hu hug
        obtain ⟨z,hzd,hzg,c,hc,hz⟩ := clear u hud hug y hyd hyg a b
        rw [← ha,← hb] at hz
        have hzA := h.linear_mem hu hy (c * L (f y)) (c * L (f u))
          (z := z) (by rw [hz,smul_sub,mul_smul,mul_smul])
        have hzB : z ∈ B := (mem z).mpr ⟨hzA,by simp [hz, smul_eq_mul, mul_comm]⟩
        apply remove_scalar hc
        rw [← hz]
        exact Submodule.subset_span ⟨z,⟨hzB,hzd,hzg⟩,rfl⟩
      have ht : L (f y) • f x - L (f x) • f y ∈ logSpan f Γ B D := hm hs
      rw [hzero,zero_smul,sub_zero] at ht
      exact remove_scalar hn ht
    apply (show logSpan f Γ A D ≤ logSpan f Γ B D from ?_) hs
    apply Submodule.span_mono
    rintro _ ⟨u,⟨hu,hud,hug⟩,rfl⟩
    exact ⟨u,⟨(mem u).mpr ⟨hu,Classical.byContradiction fun hne => hn ⟨u,hu,hud,hug,hne⟩⟩,hud,hug⟩,rfl⟩

end
end Liouville.Subgrid
