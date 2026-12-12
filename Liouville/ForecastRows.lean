import Liouville.HarmonicFit
namespace Liouville
open Filter Topology Windows Residues Residues.Cyclic
noncomputable section

/-- The real approximants may come from a specified collection of orbit classes. -/
def TestsIn (admit : OrbitClass → Prop) : TestClass := fun allowed =>
  ∀ δ : ℝ, 0 < δ → ∃ O : OrbitClass, admit O ∧
    ∀ᶠ T in atTop, FitsTests O T (allowed T) δ

theorem TestsIn.orbits {admit allowed} (h : TestsIn admit allowed) : TestOrbits allowed := by
  intro δ hd
  obtain ⟨O,_,ho⟩ := h δ hd
  exact ⟨O,ho⟩

structure ForecastRows (k : ℕ) (X : ℕ → ℕ) (Q : Marks) (O : OrbitClass) (b : ℝ) where
  g : Rows
  bound : ∀ n t, |g n t| ≤ 1
  close : ∀ᶠ n in atTop, meanOn (X n) (fun t => |readTape (Q n) t-g n t|) ≤ 1/(2*k)
  tiles : ∀ᶠ n in atTop, O.onTiles (blockLen b (X n)) (g n)

namespace ForecastRows
variable {k : ℕ} {X : ℕ → ℕ} {Q : Marks} {O : OrbitClass} {b : ℝ}
    (F : ForecastRows k X Q O b)

def subseq {φ : ℕ → ℕ} (hφ : StrictMono φ) : ForecastRows k (X ∘ φ) (Q ∘ φ) O b :=
  ⟨F.g ∘ φ,fun n => F.bound (φ n),hφ.tendsto_atTop.eventually F.close,
    hφ.tendsto_atTop.eventually F.tiles⟩

def orbit (hx : Tendsto X atTop atTop) {a : ℝ} (ha : 0 < a) (hu : 8*a < 1)
    (hab : 9*a ≤ b) : OrbitPredictor k X Q := by
  refine ⟨a,ha,hu,F.g,F.bound,F.close,O,?_⟩
  filter_upwards [F.tiles,hx.eventually (stride_room ha hab)] with n ht hs
  exact ⟨_,hs,ht⟩

end ForecastRows

namespace WindowCore
variable {k : ℕ} {w : Fin k → Bit} (A : WindowCore w)

theorem rows (pnt : PrimeAsymptotics) (hk : 0 < k)
    {admit : OrbitClass → Prop} (hs : TestsIn admit A.family.allowed) :
    ∃ O : OrbitClass, admit O ∧ ∃ b : ℝ, 0 < b ∧
      Nonempty (ForecastRows k A.X A.Q (O.tables A.family.depth) b) := by
  let e := (1/(2*(k:ℝ)))/6
  have he : 0 < e := by unfold e; positivity
  obtain ⟨O,ho,hfit⟩ := hs (e/(A.family.depth+1:ℝ)) (by positivity)
  have hg := selected_good pnt.dyadic hk w (half_pos A.hp)
  obtain ⟨b,hb,hshort⟩ := hg.shorter
  let P := selected w (A.ε/2)
  let L (n : ℕ) := A.scale.B * P (A.X n)
  have hM := hg.grows.comp A.grows
  have ht : Tendsto L atTop atTop := tendsto_atTop.2 (fun m =>
    (hM.eventually (eventually_ge_atTop m)).mono (fun n hn =>
      hn.trans (Nat.le_mul_of_pos_left _ A.scale.pos)))
  have htail := good_shift hg (show 0 < e/(A.scale.B:ℝ) by have := A.scale.pos; positivity)
  let C := O.tables A.family.depth
  let Good (n : ℕ) (g : ℕ → ℝ) := C.onTiles (blockLen b (A.X n)) g ∧
    meanOn (A.X n) (fun t => |readTape (A.Q n) t-g t|) ≤ 1/(2*k)
  have hy : ∀ᶠ n in atTop, ∃ g, (∀ t, |g t| ≤ 1) ∧ Good n g := by
    filter_upwards [ht.eventually hfit,hM.eventually A.family.available,
      hM.eventually (eventually_ge_atTop 1),A.grows.eventually (eventually_ge_atTop 2),
      A.grows.eventually htail,A.grows.eventually (hshort e he)] with n hf ha hm hx h hs'
    have hpos := A.scale.pos
    rw [← mul_div_assoc,le_div_iff₀ (by positivity : 0 < (A.scale.B:ℝ))] at h
    have hq : 1/((A.X n:ℝ)+1)*((L n):ℝ) ≤ mass (A.X n) (A.X n^2)*e := by
      change 1/((A.X n:ℝ)+1)*((2*P (A.X n):ℕ):ℝ)*2*A.scale.B ≤ _ at h
      unfold L
      push_cast at h ⊢
      linarith [mul_nonneg (show 0 ≤ mass (A.X n) (A.X n^2) by linarith [harm_lower hx]) he.le]
    have hr := A.family.fit_window O A.τ ha hm (A.remote.predictor.unit (A.remote.sub n))
      hx hs'.1 he hs'.2 hq hf
    rw [show 6*e = 1/(2*(k:ℝ)) by unfold e; ring] at hr
    exact hr
  classical
  have hall (n : ℕ) : ∃ g, (∀ t, |g t| ≤ 1) ∧
      ((∃ f, (∀ t, |f t| ≤ 1) ∧ Good n f) → Good n g) := by
    by_cases hn : ∃ f, (∀ t, |f t| ≤ 1) ∧ Good n f
    · obtain ⟨f,hf,hh⟩ := hn
      exact ⟨f,hf,fun _ => hh⟩
    exact ⟨fun _ => 0,by simp,fun h => (hn h).elim⟩
  choose g hbound hgood using hall
  exact ⟨O,ho,b,hb,⟨g,hbound,hy.mono fun n hn => (hgood n hn).2,
    hy.mono fun n hn => (hgood n hn).1⟩⟩

end WindowCore
end
end Liouville
