import Liouville.LogSeed
namespace Liouville
open Filter Topology Residues
noncomputable section

/-- A common list for all pieces of length at most B inside a single tile.
Only the part of each list entry before the tile ends is constrained. -/
def TileNet (B : ℕ) (g : ℕ → ℝ) (ε : ℝ) : Prop :=
  ∃ T ≥ B, ∃ N : ℕ, 0 < N ∧ ∃ net : Fin N → Fin B → ℝ,
    (∀ r i, |net r i| ≤ 1) ∧
    (∀ q u : ℕ, u < T → ∃ r, ∀ i : Fin B, u+i.val < T →
      |net r i - g (q*T+(u+i.val))| ≤ ε) ∧ Real.log N ≤ B*(ε/8)

theorem TileNet.splice {B : ℕ} {g : ℕ → ℝ} {ε : ℝ} (h : TileNet B g ε)
    (hb : 0 < B) (hl : Real.log B ≤ B*(ε/4)) : NetAt B g ε := by
  obtain ⟨T,hT,N,hN,net,hbnd,hcov,hsize⟩ := h
  let Z := Fin B × Fin N × Fin N
  let decode (z : Z) (i : Fin B) :=
    if i.val ≤ z.1.val then net z.2.1 i else
      net z.2.2 ⟨i.val-(z.1.val+1),by omega⟩
  let e := Fintype.equivFin Z
  refine ⟨Fintype.card Z,fun r => decode (e.symm r),?_,?_,?_⟩
  · intro r i
    dsimp only [decode]
    split <;> exact hbnd _ _
  · intro t
    let u := t%T
    let q := t/T
    have hu : u < T := Nat.mod_lt t (by omega)
    have he : q*T+u = t := by
      unfold q u
      rw [Nat.mul_comm,Nat.div_add_mod]
    obtain ⟨v,hv⟩ := hcov q u hu
    obtain ⟨w,hw⟩ := hcov (q+1) 0 (by omega)
    let l : Fin B := ⟨min B (T-u)-1,by omega⟩
    refine ⟨e (l,v,w),fun i => ?_⟩
    simp only [Equiv.symm_apply_apply,decode]
    have hcut : l.val = min B (T-u)-1 := rfl
    split
    · rw [show t+i.val = q*T+(u+i.val) by omega]
      exact hv i (by omega)
    · let b : Fin B := ⟨i.val-(l.val+1),by omega⟩
      have heq : t+i.val = (q+1)*T+(0+b.val) := by
        rw [Nat.succ_mul]
        unfold b
        simp only
        omega
      rw [heq]
      exact hw b (by omega)
  · rw [div_le_iff₀ (by positivity)]
    have hpos : (N:ℝ) ≠ 0 := by positivity
    simp only [Z,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul hpos hpos]
    linarith

theorem splice_eventually {B : ℕ → ℕ} {g : ℕ → ℕ → ℝ} (hb : Tendsto B atTop atTop)
    {ε : ℝ} (he : 0 < ε) (hn : ∀ᶠ n in atTop, TileNet (B n) (g n) ε) :
    ∀ᶠ n in atTop, NetAt (B n) (g n) ε := by
  have hh := (tendsto_natCast_atTop_atTop.comp hb).eventually
    (Real.isLittleO_log_id_atTop.def (by positivity : 0 < ε/4))
  filter_upwards [hn,hb.eventually (eventually_gt_atTop 0),hh] with n h hp hl
  apply h.splice hp
  simp only [Function.comp_apply,id_eq,Real.norm_eq_abs,Nat.abs_cast] at hl
  rw [mul_comm]
  exact (le_abs_self _).trans hl

end
end Liouville
