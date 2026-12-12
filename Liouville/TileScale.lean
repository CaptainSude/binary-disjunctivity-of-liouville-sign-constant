import Liouville.TileControl
namespace Liouville.Residues.Cyclic
open Filter Topology Finset
noncomputable section
variable {k M W N : ℕ} {ε : ℝ}

theorem reduced_lower (hw : 0 < W) (hm : 2*W*W ≤ M) :
    (M:ℝ) ≤ 2*W*(reduced M W).card := by
  have hp : 0 < (W:ℝ) := by exact_mod_cast hw
  have ht : (1:ℝ) ≤ W.totient := by exact_mod_cast Nat.totient_pos.mpr hw
  have hc := (abs_le.mp (reduced_count hw M)).1
  have hh : 2*(W:ℝ)*W ≤ M := by exact_mod_cast hm
  rw [← mul_div_assoc] at hc
  have he : (M:ℝ)*W.totient/W ≤ (reduced M W).card + (W:ℝ) := by linarith
  linarith [(div_le_iff₀ hp).mp he,mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) M)]

structure TileScale (k W : ℕ) (ε : ℝ) where
  B : ℕ
  C : ℕ
  δ : ℝ
  pos : 0 < B
  large : 2*k ≤ B
  hd : 0 < δ
  edge : 8*(k:ℝ) ≤ B*ε
  cost : 16*(k:ℝ)*δ*C*C*B*W ≤ ε

theorem scale_exists (hk : 0 < k) (hw : 0 < W) (he : 0 < ε) (C : ℕ) (hc : 0 < C) :
    ∃ D : TileScale k W ε, D.C = C := by
  obtain ⟨b,hb⟩ := exists_nat_gt (8*(k:ℝ)/ε)
  let B := max b (2*k)
  have hB : 0 < B := by unfold B; omega
  let δ := ε/(16*k*C*C*B*W)
  have hh : 8*(k:ℝ) ≤ B*ε :=
    ((div_lt_iff₀ he).mp hb).le.trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_left _ _)) he.le)
  have hd : 16*(k:ℝ)*δ*C*C*B*W ≤ ε := by
    unfold δ
    apply le_of_eq
    field_simp
  exact ⟨⟨B,C,δ,hB,le_max_right _ _,by unfold δ; positivity,hh,hd⟩,rfl⟩

namespace TileScale
variable (D : TileScale k W ε)

theorem budget (hw : 0 < W) (hm : 2*W*W ≤ M) (hn : N ≤ D.C*(D.B*M)) :
    2*(k:ℝ)*D.δ*N*N + ((reduced M W).card:ℝ)*(k*(2*M):ℕ) ≤
      ((D.B*M:ℕ):ℝ)*(ε/2)*(reduced M W).card := by
  have hd := D.hd
  have hn' : (N:ℝ) ≤ D.C*(D.B*(M:ℝ)) := by exact_mod_cast hn
  have hn2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hn' 2)
    (show 0 ≤ 2*(k:ℝ)*D.δ by positivity)
  have hh := mul_le_mul_of_nonneg_right (reduced_lower hw hm)
    (show 0 ≤ 2*(k:ℝ)*D.δ*D.C*D.C*D.B*D.B*M by positivity)
  have h1 := mul_le_mul_of_nonneg_right D.cost
    (show 0 ≤ (D.B:ℝ)*M*(reduced M W).card by positivity)
  have h2 := mul_le_mul_of_nonneg_right D.edge
    (show 0 ≤ (M:ℝ)*(reduced M W).card by positivity)
  push_cast
  linarith only [hn2,hh,h1,h2]

theorem tail {w : Fin k → Bit} {P : ℕ → ℕ} {γ : ℝ}
    (hg : GoodPath w γ P) (he : 0 < ε) :
    ∀ᶠ (x : ℕ) in atTop, 1/((x:ℝ)+1)*((D.B*P x:ℕ):ℝ) ≤ mass x (x^2)*(ε/2) := by
  have hb := D.pos
  have h := good_shift hg (show 0 < ε/(D.B:ℝ) by positivity)
  filter_upwards [h,eventually_ge_atTop 2] with x hx hx2
  rw [← mul_div_assoc,le_div_iff₀ (by positivity : 0 < (D.B:ℝ))] at hx
  push_cast at hx ⊢
  linarith [mul_nonneg (show 0 ≤ mass x (x^2) by linarith [harm_lower hx2]) he.le]

end TileScale
end
end Liouville.Residues.Cyclic
