import Liouville.ReturnBlocks
namespace Liouville.Interval
open Fit Finset Residues Subgrid Filter Topology
noncomputable section
attribute [local instance] Residues.Family.fi Residues.Family.di

structure ReturnSampler (d : ℕ) where
  D : Catalog
  c : ℕ
  e : ℕ
  L : ℝ
  pos : 0 < L
  geometry : AmbientLaw D d

variable {d : ℕ} (A : ReturnSampler d)

def ReturnSampler.Ready (F : Residues.Family (Real.log 2)) (τ : ℝ) (R n : ℕ) :=
  ∀ (Y : ℕ), 0 < Y → (∀ i, (F.moduli n i).Prime) → (∀ i, F.moduli n i ≤ Y) →
    Function.Injective (F.moduli n) → ∀ E : F.index n → ℝ,
    Expansion A.D d A.c A.e A.L τ R Y (F.moduli n) E →
      Nonempty (Comparison (F.moduli n) (fun i => 1/(F.moduli n i:ℝ))
        (fun i => |E i|) (reciprocal (F.moduli n)*τ))

theorem ReturnSampler.ready (F : Residues.Family (Real.log 2)) {τ : ℝ} (ht : 0 < τ) :
    ∃ R : ℕ, ∀ᶠ n in atTop, A.Ready F τ R n := by
  let δ := τ/4/A.L
  have hd : 0 < δ := div_pos (by positivity) A.pos
  obtain ⟨B,R,hg⟩ := A.geometry.filtered.plain.segments A.c A.e 1 δ zero_lt_one hd
  let K := A.L * errorCost d
  have hk : 0 ≤ errorCost d := by unfold errorCost; positivity
  have hb := F.total.mul (tendsto_const_nhds (x := τ/2))
  have hp := F.vanishes.abs.const_mul (B:ℝ) |>.const_mul K
  simp only [abs_zero,mul_zero] at hp
  have hz := Real.log_pos (by norm_num : (1:ℝ)<2)
  refine ⟨R+1,?_⟩
  filter_upwards [hp.eventually_lt hb (by positivity)] with n hn
  intro Y hy prime upper inj E H
  have hs (j) : Y ≤ H.size j := by
    apply le_trans _ (H.long j)
    exact (Nat.le_self_pow (by decide : 2 ≠ 0) Y).trans (Nat.le_mul_of_pos_left _ (by omega))
  choose bad card good using fun j => hg Y _ hy
    ((Nat.mul_le_mul_right _ (Nat.le_succ R)).trans (H.long j)) (H.rows j) (H.segment j)
  refine ⟨{
    pieces := H.count
    weight := fun j => |H.weight j| * (H.size j:ℝ)^(d+1)*errorCost d
    pos := fun j => by positivity
    bad := bad
    B := B
    dimension := 1
    reduce := fun j => by rw [Reduction]; exact Or.inl (card j)
    injective := inj
    peak := |F.δ n|
    nonneg := abs_nonneg _
    small := fun i => (F.small n i).trans (le_abs_self _)
    base := τ/4 + A.L*δ
    majorize := fun i => H.bound hd.le bad i (fun j => (upper i).trans (hs j))
      (fun j hj => good j _ (prime i) (upper i) hj (H.residue j i))
    budget := ?_ }⟩
  have he : A.L*δ = τ/4 := mul_div_cancel₀ _ A.pos.ne'
  rw [he,← sum_mul,show cap B 1 = B by simp [cap]]
  have ht' := mul_le_mul_of_nonneg_right H.total hk
  apply (add_le_add_left (mul_le_mul_of_nonneg_right ht'
    (by positivity : 0 ≤ (B:ℝ)* |F.δ n|)) _).trans
  change K * ((B:ℝ)* |F.δ n|) < reciprocal (F.moduli n)*(τ/2) at hn
  unfold K reciprocal at *
  linarith

end
end Liouville.Interval
