import Liouville.TileHarmonic
namespace Liouville.Residues.Cyclic
open Finset
noncomputable section
variable {k M W T N x : ℕ} {δ ε : ℝ} {A G : ℕ → ℝ}

def onTile (A : ℕ → ℝ) (x T j a : ℕ) := A (x+1+T*j+a)

theorem origin_tile (w : Fin k → Bit) (x T j M W a : ℕ) (A : ℕ → ℝ) :
    atOrigin w M W A (x+1+T*j+a) = atOrigin w M W (onTile A x T j) a := by
  simp only [atOrigin,orientSite,onTile,← Nat.add_assoc]

theorem full_tile [NeZero N] (hk : 0 < k) (w : Fin k → Bit)
    (hr : 0 < (reduced M W).card) (h : TileCube k T M N A G δ)
    (budget : 2*k*δ*N*N + ((reduced M W).card:ℝ)*(k*(2*M):ℕ) ≤
      (T:ℝ)*ε*(reduced M W).card) :
    (∑ a ∈ range T, (atOrigin w M W G a - atOrigin w M W A a)) ≤ T*ε := by
  rw [sum_sub_distrib]
  apply le_of_mul_le_mul_right _ (by exact_mod_cast hr : 0 < ((reduced M W).card:ℝ))
  rw [sub_mul]
  have hg := (edge hk w M W T h.unitG).2
  have ha := (edge hk w M W T h.unitA).1
  have hh := (abs_le.mp (h.pair hk w W)).2
  linarith

structure TileControl {k : ℕ} (w : Fin k → Bit) (x M W : ℕ)
    (A : ℕ → ℝ) (score ε : ℝ) where
  G : ℕ → ℝ
  exact_score : score = roughScore w x M W G
  T : ℕ
  N : ℕ
  nz : NeZero N
  δ : ℝ
  tiles : ∀ j, @TileCube k T M N nz (onTile A x T j) (onTile G x T j) δ
  unit : ∀ n, G n ∈ Set.Icc (0:ℝ) 1
  budget : 2*k*δ*N*N + ((reduced M W).card:ℝ)*(k*(2*M):ℕ) ≤
      (T:ℝ)*(ε/2)*(reduced M W).card
  tail : 1/((x:ℝ)+1)*T ≤ mass x (x^2)*(ε/2)

theorem TileControl.compare {w : Fin k → Bit} {score : ℝ}
    (D : TileControl w x M W A score ε) (hx : 2 ≤ x) (hw : 0 < W) (hm : W ≤ M)
    (hk : 0 < k) (he : 0 < ε) (ha : ∀ n, A n ∈ Set.Icc (0:ℝ) 1) :
    score ≤ roughScore w x M W A + ε := by
  letI := D.nz
  let f (n : ℕ) := atOrigin w M W D.G n - atOrigin w M W A n
  have hu (n : ℕ) : f n ≤ 1 := (sub_le_self _ (origin_unit hk w M W n ha).1).trans
    (origin_unit hk w M W n D.unit).2
  have h (j : ℕ) : ∑ i ∈ range D.T, f (x+1+D.T*j+i) ≤ D.T*(ε/2) := by
    simp only [f,origin_tile w x D.T j M W]
    exact full_tile hk w (reduced_pos hw hm) (D.tiles j) D.budget
  have hh := tile_harmonic hx (D.tiles 0).pos (half_pos he).le hu h D.tail
  unfold f at hh
  rw [mean_sub,origin_mean,origin_mean] at hh
  rw [D.exact_score]
  linarith

end
end Liouville.Residues.Cyclic
