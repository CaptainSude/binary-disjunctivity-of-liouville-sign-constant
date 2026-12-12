import Liouville.NilCatalogMasked
namespace Liouville.NilCatalog
open Fit
noncomputable section

variable {A : OrbitCharts} {K : ℝ} {q : ℕ} {f : A.Y → ℝ} {g : Row}

/-- Restriction along a positive-step progression changes the path and
the mask while leaving the observable and mask period fixed. -/
theorem masked_progression (hg : g ∈ masked A f q) (a d : ℕ) (hd : 0 < d) :
    (fun i => g (a+d*i)) ∈ masked A f q := by
  obtain ⟨p,hp,w,hw,hper,rfl⟩ := hg
  refine ⟨_,A.progression p hp a d hd,fun i => w (a+d*i),fun _ => hw _,?_,rfl⟩
  intro i j hij
  apply hper
  rw [Nat.add_mod, Nat.add_mod a (d*j), Nat.mul_mod, Nat.mul_mod d j, hij]

theorem masked_translate (hg : g ∈ masked A f q) (a : ℕ) :
    (fun i => g (a+i)) ∈ masked A f q := by
  simpa only [one_mul] using masked_progression hg a 1 one_pos

theorem maskedFamily_progression (hg : g ∈ maskedFamily A K q) (a d : ℕ) (hd : 0 < d) :
    (fun i => g (a+d*i)) ∈ maskedFamily A K q := by
  obtain ⟨f,hf,hg⟩ := hg
  exact ⟨f,hf,masked_progression hg a d hd⟩

theorem maskedFamily_translate (hg : g ∈ maskedFamily A K q) (a : ℕ) :
    (fun i => g (a+i)) ∈ maskedFamily A K q := by
  simpa only [one_mul] using maskedFamily_progression hg a 1 one_pos

/-- The original chart already contains exactly the nonnegative translates
of its paths, so the same Malcev model works at every induction level. -/
theorem translate_paths (A : OrbitCharts) :
    A.paths = {g | ∃ p ∈ A.paths, ∃ a : ℕ, g = fun i => p (a+i)} := by
  apply Set.Subset.antisymm
  · exact fun p hp => ⟨p,hp,0,by simp⟩
  rintro _ ⟨p,hp,a,rfl⟩
  simpa only [one_mul] using A.progression p hp a 1 one_pos

theorem translate_model (A : OrbitCharts) (m : MalcevModel A) :
    ∃ (B : OrbitCharts) (n : MalcevModel B), n.dim = m.dim ∧
      ∀ K q, ∀ g ∈ maskedFamily A K q, ∀ a : ℕ, (fun i => g (a+i)) ∈ maskedFamily B K q :=
  ⟨A,m,rfl,fun _ _ _ hg a => maskedFamily_translate hg a⟩

end
end Liouville.NilCatalog
