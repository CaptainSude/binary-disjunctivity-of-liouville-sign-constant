import Liouville.TableCover
namespace Liouville
open Filter Topology Generated
noncomputable section

/-- A finite list of coordinate boxes at fixed accuracy. The dependence
on the coordinates may grow polynomially in the position. -/
structure Charts (S : Set (ℕ → ℝ)) (ε : ℝ) where
  L : ℕ
  pos : 0 < L
  d : ℕ
  r : ℕ
  C : ℝ
  nonneg : 0 ≤ C
  value : Fin L → (Fin d → ℝ) → ℕ → ℝ
  fit : ∀ f ∈ S, ∃ l x, (∀ j, x j ∈ Set.Icc (0:ℝ) 1) ∧
    ∀ t, |value l x t - f t| ≤ ε
  regular : ∀ l x y, (∀ j, x j ∈ Set.Icc (0:ℝ) 1) → (∀ j, y j ∈ Set.Icc (0:ℝ) 1) →
    ∀ δ : ℝ, (∀ j, |x j-y j| ≤ δ) → ∀ B : ℕ, 0 < B → ∀ t < B,
      |value l x t-value l y t| ≤ C*(B:ℝ)^r*δ

theorem mesh_round {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) {B : ℕ} (hb : 1 < B) (r : ℕ) :
    ∃ i : Fin (B^(r+2)), (i.val:ℝ)/B^(r+1) ∈ Set.Icc (0:ℝ) 1 ∧
      |(i.val:ℝ)/B^(r+1)-x| ≤ 1/B^(r+1) := by
  have hp : 0 < (B:ℝ) := by exact_mod_cast (show 0 < B by omega)
  let z := x*(B:ℝ)^(r+1)
  have hz : 0 ≤ z := mul_nonneg hx.1 (by positivity)
  have hu : z ≤ (B:ℝ)^(r+1) := mul_le_of_le_one_left (by positivity) hx.2
  have hlt : ⌊z⌋₊ < B^(r+2) := by
    rw [Nat.floor_lt hz]
    exact hu.trans_lt (by exact_mod_cast Nat.pow_lt_pow_right hb (show r+1 < r+2 by omega))
  refine ⟨⟨_,hlt⟩,?_,?_⟩
  · exact ⟨by positivity,(div_le_one (by positivity)).mpr ((Nat.floor_le hz).trans hu)⟩
  change |(⌊z⌋₊:ℝ)/B^(r+1)-x| ≤ _
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr
    ((div_le_iff₀ (by positivity)).mpr (Nat.floor_le hz))),sub_le_iff_le_add,
    ← add_div,le_div_iff₀ (by positivity),add_comm (1:ℝ)]
  exact (Nat.lt_floor_add_one z).le

theorem mesh_error {C ε : ℝ} {B : ℕ} (hb : 1 < B) (he : 0 < ε)
    (hc : 2*C/ε ≤ B) (r : ℕ) :
    C * (B:ℝ)^r * (1/B^(r+1)) ≤ ε/2 := by
  have hp : 0 < (B:ℝ) := by exact_mod_cast (show 0 < B by omega)
  rw [div_le_iff₀ he] at hc
  rw [pow_succ,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_right hc (pow_nonneg hp.le r)]

namespace Charts
variable {S : Set (ℕ → ℝ)} {ε : ℝ}

theorem cover (A : Charts S (ε/2)) (hs : ∀ f ∈ S, ∀ t, |f t| ≤ 1) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ B : ℕ in atTop,
    ∃ N : ℕ, 0 < N ∧ Real.log N ≤ C * Real.log B ∧
    ∃ net : Fin N → Fin B → ℝ, (∀ r i, |net r i| ≤ 1) ∧
      ∀ f ∈ S, ∃ r, ∀ i : Fin B, |net r i - f i.val| ≤ ε := by
  obtain ⟨K,hK,hk⟩ := log_overhead A.L A.pos A.d (by positivity : 0 < ((A.r+2:ℕ):ℝ))
  refine ⟨K,hK,?_⟩
  filter_upwards [hk,eventually_gt_atTop 1,(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (2*A.C/ε))] with B hlog hb hc
  let Z := Fin A.L × (Fin A.d → Fin (B^(A.r+2)))
  let e := Fintype.equivFin Z
  have hp : 0 < B := by omega
  haveI : Nonempty (Fin A.L) := ⟨⟨0,A.pos⟩⟩
  haveI : Nonempty (Fin (B^(A.r+2))) := ⟨⟨0,by positivity⟩⟩
  let coord (z : Z) (j : Fin A.d) := ((z.2 j).val:ℝ)/B^(A.r+1)
  refine ⟨Fintype.card Z,Fintype.card_pos,?_,fun r i =>
    unitClip (A.value (e.symm r).1 (coord (e.symm r)) i.val),fun _ _ => clip_bound _,?_⟩
  · simp only [Z,Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,Nat.cast_mul]
    rw [Nat.cast_pow]
    apply hlog _ (by positivity)
    rw [Nat.cast_pow,Real.log_pow]
  intro f hf
  obtain ⟨l,x,hx,hfit⟩ := A.fit f hf
  choose y hy hdist using fun j => mesh_round (hx j) hb A.r
  refine ⟨e (l,y),fun i => ?_⟩
  simp only [Equiv.symm_apply_apply]
  rw [← clip_fixed (hs f hf i.val)]
  apply (clip_lip _ _).trans
  have hr := A.regular l (coord (l,y)) x hy hx _ hdist B hp i.val i.isLt
  apply (abs_sub_le _ (A.value l x i.val) _).trans
  exact (add_le_add (hr.trans (mesh_error hb he hc A.r)) (hfit i.val)).trans_eq (by ring)

end Charts
end
end Liouville
