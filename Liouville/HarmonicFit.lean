import Liouville.PredictorScale
namespace Liouville
open Residues Residues.Cyclic Finset
noncomputable section
variable {T U x : ℕ} {e : ℝ}

theorem harmonic_fit (O : OrbitClass) (Q : ℕ → ℝ) (hq : ∀ t, |Q t| ≤ 1)
    (hx : 2 ≤ x) (ht : 0 < T) (hu : 0 < U) (he : 0 < e)
    (hsize : (U:ℝ) ≤ T*e) (htail : 1/((x:ℝ)+1)*T ≤ mass x (x^2)*e)
    (h : ∀ j : ℕ, ∃ f ∈ O.family, ∑ i ∈ range T, |Q (x+1+T*j+i)-f i| ≤ T*(2*e)) :
    ∃ g : ℕ → ℝ, (∀ t, |g t| ≤ 1) ∧ O.onTiles U g ∧
      meanOn x (fun t => |Q t-g t|) ≤ 6*e := by
  choose v hv hf using h
  let g := realign (x+1) T U v
  have hb (t : ℕ) : |g t| ≤ 1 := O.bounded _ (hv _) _
  refine ⟨g,hb,realign_tiles hv _ _ hu,?_⟩
  let E := fun t => (1/2:ℝ)*|Q t-g t|
  have he' (i : ℕ) : E i ≤ 1 := by
    unfold E
    linarith [(abs_sub _ _).trans (add_le_add (hq i) (hb i))]
  have hl (j : ℕ) : ∑ i ∈ range T, E (x+1+T*j+i) ≤ T*(2*e) := by
    unfold E
    rw [← mul_sum]
    have hh := realign_cost (b := x+1) (T := T) (v := v) hq
      (fun j => O.bounded _ (hv j)) hu j
    unfold g
    linarith [hf j]
  have hm := tile_harmonic hx ht (by positivity) he' hl htail
  unfold E at hm
  rw [mean_mul] at hm
  linarith

namespace Residues.Cyclic.Family
variable {k W M : ℕ} {γ : ℝ} {D : TileScale k W γ} (R : Family D)

theorem fit_window (O : OrbitClass) (τ : ℝ)
    (h : Nonempty (InverseAt D M R.c (R.allowed (D.B*M)))) (hm : 0 < M)
    {A : ℕ → ℝ} (ha : ∀ i, A i ∈ Set.Icc (0:ℝ) 1)
    (hx : 2 ≤ x) (hu : 0 < U) (he : 0 < e)
    (hsize : (U:ℝ) ≤ M*e) (htail : 1/((x:ℝ)+1)*(D.B*M:ℕ) ≤ mass x (x^2)*e)
    (fits : FitsTests O (D.B*M) (R.allowed (D.B*M)) (e/(R.depth+1:ℝ))) :
    ∃ g : ℕ → ℝ, (∀ t, |g t| ≤ 1) ∧ (O.tables R.depth).onTiles U g ∧
      meanOn x (fun t => |readMark (forecast τ (R.projected x M A t))-g t|) ≤ 6*e := by
  have hs : (U:ℝ) ≤ (D.B*M:ℕ)*e :=
    hsize.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_mul_of_pos_left M D.pos) he.le)
  apply harmonic_fit _ _ (fun t => mark_bound _) hx (Nat.mul_pos D.pos hm) hu he hs htail
  intro j
  obtain ⟨f,hf,hl⟩ := R.signed_fit O h hm ha fits x j τ
  refine ⟨f,hf,hl.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith

end Residues.Cyclic.Family
end
end Liouville
