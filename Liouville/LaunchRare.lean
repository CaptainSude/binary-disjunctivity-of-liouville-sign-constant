import Liouville.LaunchScales
import Liouville.LaunchBins
namespace Liouville.Launch
open Finset Filter Sliding Fit NilCatalog
noncomputable section
open scoped Classical

variable {U : Sliding.Scales} {φ : ℕ → ℕ} {p : ℕ → ℝ} {δ ε : ℝ}
  {d X H k : ℕ}


private theorem rare_ratio {P : ℝ} (hp : 1 ≤ P) (hs : 10 ≤ (H:ℝ)/P)
    (hk : k ∈ range 4) :
    ((2^k * base X P : ℕ):ℝ) ≤ 200*size X H * (span H P:ℝ) := by
  have hp' : 0 < P := by linarith
  have hr : 0 < (H:ℝ)/P := by linarith
  have hH := (div_pos_iff_of_pos_right hp').mp hr
  have hu : 0 ≤ size X H := by unfold size site length; positivity
  have hpow : (2:ℝ)^k ≤ 8 := by
    have hk' : k ≤ 3 := Nat.le_of_lt_succ (mem_range.mp hk)
    exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk').trans (by norm_num)
  have hspan : (H:ℝ)/P ≤ (span H P:ℝ) := by
    unfold span
    push_cast
    linarith only [hs,Nat.le_ceil (2*((H:ℝ)/P))]
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  calc
    _ ≤ 8*((X:ℝ)/(4*P)) := mul_le_mul hpow
      (Nat.floor_le (by positivity)) (Nat.cast_nonneg _) (by norm_num)
    _ = 200*size X H * ((H:ℝ)/P) := by
      unfold size site length
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hspan (by positivity)

private theorem rare_piece (ht : Tendsto φ atTop atTop)
    (hp : ∀ᶠ i in atTop, 1 ≤ p i ∧ (p i)^10 ≤ U.H (φ i))
    (hl : Lower d) (T : Test d) (he : 0 < ε) (hk : k ∈ range 4) :
    ∀ᶠ i in atTop, let X := U.X (φ i); let H := U.H (φ i)
      ∀ r : ℕ, ∀ B : Finset ℕ, 10 ≤ (H:ℝ)/p i →
      (∀ j ∈ B, j%500 = r ∧
        origin H (p i) j ∈ Ico (2^k*base X (p i)) (2^k*base X (p i)+2^k*base X (p i)) ∧
        mismatch T sign (origin H (p i) j) (span H (p i))) →
      (B.card:ℝ) ≤ ε*(200*size X H) := by
  obtain ⟨V,hx,hh⟩ := smaller ht hp k
  have hrare := hl T V ε he
  unfold Test.bad at hrare
  rw [hx,hh] at hrare
  filter_upwards [hrare,hp] with i hi hp'
  dsimp only
  intro r B hs hB
  let f := origin (U.H (φ i)) (p i)
  have ho : Monotone f := origin_mono hs
  have hg (j) (hj : j ∈ B) (l) (hl : l ∈ B) (hjl : j < l) :
      f j + 100*span (U.H (φ i)) (p i) ≤ f l := by
    have h₁ := (hB j hj).1
    have h₂ := (hB l hl).1
    exact separated hs (by omega)
  have hspan : 0 < span (U.H (φ i)) (p i) := by unfold span; omega
  have hinj : Set.InjOn f B := by
    intro j hj l hl h
    rcases lt_trichotomy j l with h' | h' | h'
    · have := hg j hj l hl h'
      omega
    · exact h'
    have := hg l hl j hj h'
    omega
  have hcount : ((B.image f).card:ℝ) * span (U.H (φ i)) (p i) ≤
      ε * ((2^k*base (U.X (φ i)) (p i):ℕ):ℝ) := by
    apply hi
    · constructor
      · intro y hy
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
        exact (hB j hj).2.1
      intro y hy z hz hyz
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      obtain ⟨l,hl,rfl⟩ := mem_image.mp hz
      exact hg j hj l hl (lt_of_not_ge fun h => hyz.not_ge (ho h))
    intro y hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact (hB j hj).2.2
  rw [card_image_of_injOn hinj] at hcount
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hspan : 0 < (span (U.H (φ i)) (p i):ℝ))
  exact hcount.trans ((mul_le_mul_of_nonneg_left (rare_ratio hp'.1 hs hk) he.le).trans_eq
    (mul_assoc _ _ _).symm)


private theorem rare_cover {j b : ℕ} (hl : b ≤ j) (hu : j < 16*b) :
    ∃ k ∈ range 4, j ∈ Ico (2^k*b) (2^k*b+2^k*b) := by
  by_cases h : j < 2*b
  · exact ⟨0,by simp,by simp; omega⟩
  by_cases h' : j < 4*b
  · exact ⟨1,by simp,by simp; omega⟩
  by_cases h'' : j < 8*b
  · exact ⟨2,by simp,by norm_num; omega⟩
  exact ⟨3,by simp,by norm_num; omega⟩

/-- The exceptional bins for a finite family of lower-dimensional tests
have arbitrarily small total density. We split into four dyadic intervals
and 500 residue classes to enforce the spacing on the smaller scales. -/
theorem rare (ht : Tendsto φ atTop atTop)
    (hp : ∀ᶠ i in atTop, 1 ≤ p i ∧ (p i)^10 ≤ U.H (φ i))
    (hl : Lower d) (L : Finset (Test d)) (hδ : 0 < δ) :
    ∀ᶠ i in atTop, let X := U.X (φ i); let H := U.H (φ i)
      ∀ B : Finset ℕ, 10 ≤ (H:ℝ)/p i →
      (∀ j ∈ B, base X (p i) ≤ origin H (p i) j ∧ origin H (p i) j < 16*base X (p i) ∧
        ∃ T ∈ L, mismatch T sign (origin H (p i) j) (span H (p i))) →
      (B.card:ℝ) ≤ δ*size X H := by
  let ε := δ/2000/200/((L.card:ℝ)+1)
  have he : 0 < ε := by unfold ε; positivity
  have hall := (eventually_all_finset (range 4)).mpr fun k hk =>
    (eventually_all_finset L).mpr fun T _ => rare_piece ht hp hl T he hk
  filter_upwards [hall] with i hi
  intro X H B hs hB
  have hres : ∃ R : Finset ℕ, R.card = 500 ∧ ∀ j : ℕ, j%500 ∈ R :=
    ⟨range 500,card_range _,fun j => mem_range.mpr (Nat.mod_lt _ (by decide))⟩
  obtain ⟨R,hr,hmod⟩ := hres
  let S := range 4 ×ˢ (R ×ˢ L)
  let F := fun w : ℕ × ℕ × Test d =>
    let c := 2^w.1*base X (p i)
    B.filter fun j => j%500 = w.2.1 ∧ origin H (p i) j ∈ Ico c (c+c) ∧
      mismatch w.2.2 sign (origin H (p i) j) (span H (p i))
  have hsub : B ⊆ S.biUnion F := by
    intro j hj
    obtain ⟨h₁,h₂,T,hT,hm⟩ := hB j hj
    obtain ⟨k,hk,hk'⟩ := rare_cover h₁ h₂
    exact mem_biUnion.mpr ⟨(k,j%500,T),mem_product.mpr ⟨hk,mem_product.mpr
      ⟨hmod _,hT⟩⟩,mem_filter.mpr ⟨hj,rfl,hk',hm⟩⟩
  have hcard : (B.card:ℝ) ≤ ∑ w ∈ S, ((F w).card:ℝ) := by
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr ((card_le_card hsub).trans card_biUnion_le)
  have hu : ∀ w ∈ S, ((F w).card:ℝ) ≤ ε*(200*size X H) := by
    rintro ⟨k,r,T⟩ hw
    obtain ⟨hk,hw⟩ := mem_product.mp hw
    have hT := (mem_product.mp hw).2
    exact hi k hk T hT r _ hs (fun j hj => (mem_filter.mp hj).2)
  apply hcard.trans
  apply (sum_le_card_nsmul _ _ _ hu).trans
  rw [nsmul_eq_mul]
  have hS : S.card = 2000*L.card := by
    simp only [S,card_product,card_range,hr]
    ring
  rw [hS,Nat.cast_mul,Nat.cast_ofNat]
  have hsize : 0 ≤ size X H := by unfold size site length; positivity
  calc
    _ ≤ 2000*((L.card:ℝ)+1)*(ε*(200*size X H)) := by gcongr; linarith
    _ = _ := by unfold ε; field_simp

end
end Liouville.Launch
