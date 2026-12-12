import Liouville.LocalFibres
namespace Liouville.LocalSieve
open Finset Collision Sieve
noncomputable section
variable {S H : Type} [Group S] [Group H]

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]

theorem fixed_adjoint {T : E → E} {U : F → F} {A : E → F} {B : F → E}
    (adj : ∀ x y, inner ℂ (A x) y = inner ℂ x (B y))
    (inter : ∀ x, A (T x) = U (A x))
    (ht : ∀ x y, inner ℂ (T x) (T y) = inner ℂ x y)
    (hu : ∀ x y, inner ℂ (U x) (U y) = inner ℂ x y)
    (hs : Function.Surjective T) {w : F} (hw : U w = w) :
    T (B w) = B w := by
  apply ext_inner_left ℂ
  intro z
  obtain ⟨x,rfl⟩ := hs z
  rw [ht,← adj,← adj,inter]
  exact (by simpa only [hw] using (hu (A x) w).symm)

theorem centred_pullback {p : Pair → S →* H} {t : Finset Pair}
    (T : H → E → E) (U : S → F → F) (A : Pair → E → F) (B : Pair → F → E)
    (v : Pair → E)
    (ht : ∀ h x y, inner ℂ (T h x) (T h y) = inner ℂ x y)
    (hu : ∀ g x y, inner ℂ (U g x) (U g y) = inner ℂ x y)
    (hs : ∀ h, Function.Surjective (T h)) (hone : ∀ x, T 1 x = x)
    (adj : ∀ i ∈ t, ∀ x y, inner ℂ (A i x) y = inner ℂ x (B i y))
    (inter : ∀ i ∈ t, ∀ g x, A i (T (p i g) x) = U g (A i x))
    (hz : ∀ i ∈ t, ∀ j ∈ t, ¬ (p j).ker ≤ (p i).ker →
      ∀ w, Fixed T ((p j).ker.map (p i)) w → inner ℂ (v i) w = 0) :
    Centred U p t (fun i => A i (v i)) := by
  constructor
  · intro i hi g hg
    rw [← inter i hi,MonoidHom.mem_ker.mp hg,hone]
  intro i hi j hj hn w hw
  rw [adj i hi]
  apply hz i hi j hj hn
  rintro _ ⟨g,hg,rfl⟩
  exact fixed_adjoint (adj i hi) (inter i hi g) (ht _) (hu g) (hs _) (hw g hg)
end
end Liouville.LocalSieve
