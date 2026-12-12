import Liouville.TileScale
namespace Liouville.Residues.Cyclic
open Finset Filter
noncomputable section
variable {k M W x : ℕ} {ε : ℝ} {w : Fin k → Bit} {S : TileSample k}
    {site : Fin S.size → Fin k → ℕ} {A : ℕ → ℝ}

def SampleLaw (x M W : ℕ) (S : TileSample k) (site : Fin S.size → Fin k → ℕ) :=
  ∀ F : (Fin k → ℕ) → ℝ, ∑ r, S.wt r * F (site r) =
    ∑ q ∈ range M, roughWeight M W q * meanOn x (fun n => F (fun i => n+i.val*(M+1+q)))

theorem SampleLaw.score (h : SampleLaw x M W S site) (G : ℕ → ℝ)
    (hG : ∀ r i, (S.row r).p i = orientSite w G i (site r i)) :
    S.test = roughScore w x M W G := by
  refine Eq.trans ?_ (h (fun z => pairTest (fun i => orientSite w G i (z i))))
  unfold TileSample.test TileSample.avg
  apply sum_congr rfl
  intro r _
  dsimp only
  rw [show (S.row r).p = fun i => orientSite w G i (site r i) from funext (hG r)]

theorem SampleLaw.progression (h : SampleLaw x M W S site) (hx : 2 ≤ x)
    (hw : 0 < W) (hm : W ≤ M) {slack : ℝ}
    (hs : 1/((x:ℝ)+1)*((2*M:ℕ):ℝ)*2*(k*k:ℕ) ≤ mass x (x^2)*slack) :
    Nonempty (ProgressionLaw x S.wt site slack) := by
  refine ⟨⟨by linarith [harm_lower hx],M,fun i => M+1+i.val,fun i => roughWeight M W i.val,
    ?_,?_,?_,?_⟩⟩
  · intro i
    unfold roughWeight
    dsimp only
    split <;> positivity
  · rw [Fin.sum_univ_eq_sum_range]
    exact rough_total (reduced_pos hw hm)
  · intro F
    rw [h F,← Fin.sum_univ_eq_sum_range]
    rfl
  · intro t
    apply le_trans _ hs
    have hq : M+1+t.val ≤ 2*M := by omega
    have hb (i : Fin k) (_ : i ∈ univ) :
        1/((x:ℝ)+1)*((2*(i.val*(M+1+t.val)):ℕ):ℝ) ≤
        1/((x:ℝ)+1)*((2*(k*(2*M)):ℕ):ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Nat.cast_le.mpr (Nat.mul_le_mul_left _ (Nat.mul_le_mul i.isLt.le hq))
    refine (sum_le_sum hb).trans_eq ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    ring

structure TileData (w : Fin k → Bit) (D : TileScale k W ε) (x M : ℕ) (S : TileSample k)
    (site : Fin S.size → Fin k → ℕ) (A : ℕ → ℝ) where
  law : SampleLaw x M W S site
  G : ℕ → ℝ
  projected : ∀ r i, (S.row r).p i = orientSite w G i (site r i)
  unit : ∀ n, G n ∈ Set.Icc (0:ℝ) 1
  N : ℕ
  nz : NeZero N
  upper : N ≤ D.C*(D.B*M)
  tiles : ∀ j, @TileCube k (D.B*M) M N nz (onTile A x (D.B*M) j) (onTile G x (D.B*M) j) D.δ

variable {D : TileScale k W ε}

def TileData.control (E : TileData w D x M S site A) (hw : 0 < W) (hm : 2*W*W ≤ M)
    (ht : 1/((x:ℝ)+1)*((D.B*M:ℕ):ℝ) ≤ mass x (x^2)*(ε/2)) :
    TileControl w x M W A S.test ε where
  G := E.G
  exact_score := E.law.score E.G E.projected
  T := D.B*M
  N := E.N
  nz := E.nz
  δ := D.δ
  tiles := E.tiles
  unit := E.unit
  budget := D.budget hw hm E.upper
  tail := ht

end
end Liouville.Residues.Cyclic
