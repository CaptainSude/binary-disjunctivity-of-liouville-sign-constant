import Liouville.PeriodicBase
namespace Liouville.Sliding
open Finset Filter Topology Fit
noncomputable section

def Rare (A : Scales) (bad : ℕ → ℕ → Prop) :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ S : Finset ℕ,
    Spaced (A.X n) (A.H n) S → (∀ x ∈ S, bad n x) → (S.card:ℝ)*A.H n ≤ δ*A.X n

theorem Few.rare {F : Set Row} (h : Few F) (A : Scales) {η : ℝ} (he : 0 < η) :
    Rare A (fun n => Hit F (A.H n) η) := fun δ => h A η δ he

def Many (A : Scales) (F : Set Row) (η δ : ℝ) (n : ℕ) (S : Finset ℕ) :=
  Spaced (A.X n) (A.H n) S ∧ δ*A.X n < (S.card:ℝ)*A.H n ∧
  ∀ x ∈ S, Hit F (A.H n) η x

variable {A : Scales} {F : Set Row} {η δ : ℝ} {bad : ℕ → ℕ → ℕ → Prop}

theorem prune (hr : ∀ j, Rare A (bad j)) (hd : 0 < δ) (N : ℕ) :
    ∀ᶠ n in atTop, ∀ S, Many A F η δ n S → ∃ T,
      Many A F η (δ/2) n T ∧ ∀ x ∈ T, ∀ j ≤ N, ¬bad j n x := by
  classical
  have hb : ∀ᶠ n in atTop, ∀ j : Fin (N+1), ∀ S : Finset ℕ,
      Spaced (A.X n) (A.H n) S → (∀ x ∈ S, bad j n x) →
        (S.card:ℝ)*A.H n ≤ δ/2/((N+1:ℕ):ℝ)*A.X n :=
    eventually_all.mpr fun j => hr j _ (by positivity)
  filter_upwards [hb] with n hn
  rintro S ⟨hs,hu,hh⟩
  let U := fun j : Fin (N+1) => S.filter (bad j n)
  let B := univ.biUnion U
  have ht := sum_le_sum (s := univ) (fun j => fun _ => hn j (U j)
    (hs.sub (filter_subset _ _)) (fun _ hy => (mem_filter.mp hy).2))
  rw [← sum_mul,← Nat.cast_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← mul_assoc,mul_div_cancel₀ _ (by positivity)] at ht
  have hB : (B.card:ℝ)*A.H n ≤ δ/2*A.X n :=
    le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_biUnion_le) (by positivity)) ht
  refine ⟨S \ B,⟨hs.sub sdiff_subset,?_,fun x hx => hh x (mem_sdiff.mp hx).1⟩,?_⟩
  · have hc : S.card ≤ (S \ B).card + B.card := by
      exact (card_le_card (show S ⊆ (S \ B) ∪ B by intro x hx; simp [hx])).trans (card_union_le _ _)
    have hc' : (S.card:ℝ) ≤ (S \ B).card + (B.card:ℝ) := by exact_mod_cast hc
    linarith only [hu,hB,mul_le_mul_of_nonneg_right hc' (Nat.cast_nonneg (α := ℝ) (A.H n))]
  intro x hx j hj hjx
  exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨⟨j,by omega⟩,mem_univ _,
    mem_filter.mpr ⟨(mem_sdiff.mp hx).1,hjx⟩⟩)

end
end Liouville.Sliding
