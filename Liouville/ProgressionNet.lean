import Liouville.MixedDivision
namespace Liouville
open Filter Residues
noncomputable section

/-- One net for arithmetic progressions starting anywhere inside a tile.
Only the initial segment still in that tile is prescribed. -/
def ProgressionNet (B D : ℕ) (g : ℕ → ℝ) (ε : ℝ) : Prop :=
  ∃ T ≥ D*B, ∃ N : ℕ, 0 < N ∧ ∃ net : Fin N → Fin B → ℝ,
    (∀ r i, |net r i| ≤ 1) ∧
    (∀ d ≤ D, 0 < d → ∀ q u : ℕ, u < T → ∃ r, ∀ i : Fin B, u+d*i.val < T →
      |net r i - g (q*T+(u+d*i.val))| ≤ ε) ∧ Real.log N ≤ B*(ε/8)

namespace ProgressionNet
variable {B D : ℕ} {g : ℕ → ℝ} {ε : ℝ}

theorem tile (h : ProgressionNet B D g ε) (hd : 1 ≤ D) : TileNet B g ε := by
  obtain ⟨T,hT,N,hN,net,hb,hc,hl⟩ := h
  have ht := Nat.mul_le_mul_right B hd
  exact ⟨T,by omega,N,hN,net,hb,by simpa using hc 1 hd one_pos,hl⟩

theorem splice (h : ProgressionNet B D g ε) (hb : 0 < B)
    (hl : Real.log B ≤ B*(ε/4)) {d : ℕ} (hd : 0 < d) (hd' : d ≤ D) :
    NetAt B (fun t => g (d*t)) ε := by
  obtain ⟨T,hT,N,hN,net,hbnd,hcov,hsize⟩ := h
  have hspan := (Nat.mul_le_mul_right B hd').trans hT
  have ht := (Nat.mul_pos hd hb).trans_le hspan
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
    let u := (d*t)%T
    let q := (d*t)/T
    have hu : u < T := Nat.mod_lt _ ht
    have he : q*T+u = d*t := by unfold q u; rw [Nat.mul_comm,Nat.div_add_mod]
    let p := fun i : ℕ => u+d*i < T
    letI : DecidablePred p := fun i => Nat.decLt _ _
    let l := Nat.findGreatest p (B-1)
    have hlb : l ≤ B-1 := Nat.findGreatest_le _
    have hp : u+d*l < T := Nat.findGreatest_spec (P := p) (Nat.zero_le (B-1))
      (show u+d*0 < T by simpa)
    let u' := u+d*(l+1)-T
    have hu' : u' < T := by
      have := (Nat.mul_le_mul_left d (show l+1 ≤ B by omega)).trans hspan
      unfold u'
      omega
    obtain ⟨v,hv⟩ := hcov d hd' hd q u hu
    obtain ⟨w,hw⟩ := hcov d hd' hd (q+1) u' hu'
    refine ⟨e (⟨l,by omega⟩,v,w),fun i => ?_⟩
    simp only [Equiv.symm_apply_apply,decode]
    split
    · rename_i hi
      rw [Nat.mul_add,← he,add_assoc]
      exact hv i (by have := Nat.mul_le_mul_left d hi; omega)
    · rename_i hi
      have hc : ¬u+d*(l+1) < T :=
        Nat.findGreatest_is_greatest (P := p) (n := B-1) (show l < l+1 by omega) (by omega)
      let b : Fin B := ⟨i.val-(l+1),by omega⟩
      have hsum : u'+d*b.val+T = u+d*i.val := by
        have eq : d*i.val = d*(l+1)+d*b.val := by
          rw [← Nat.mul_add,show l+1+b.val = i.val by unfold b; simp; omega]
        unfold u'
        omega
      have heq : d*(t+i.val) = (q+1)*T+(u'+d*b.val) := by
        rw [Nat.succ_mul,Nat.mul_add]
        omega
      rw [heq]
      exact hw b (by have := (Nat.mul_le_mul_left d i.isLt.le).trans hspan; omega)
  · rw [div_le_iff₀ (by positivity)]
    have hpos : (N:ℝ) ≠ 0 := by positivity
    simp only [Z,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul hpos hpos]
    linarith

end ProgressionNet

def strideCap (a : ℝ) (x : ℕ) := max 1 ⌊(radius a x)^8⌋₊

theorem band_le_cap {a : ℝ} {x : ℕ} (i : Band a x) : i.val ≤ strideCap a x :=
  le_max_of_le_right (Nat.le_floor (logBand_mem.mp i.property).2.2)

def ProgressionBlocks (a : ℝ) (X : ℕ → ℕ) (g : ℕ → ℕ → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    ProgressionNet (blockLen a (X n)) (strideCap a (X n)) (g n) ε

namespace ProgressionBlocks
variable {a : ℝ} {X : ℕ → ℕ} {f : ℕ → ℕ → ℝ}

theorem tile (h : ProgressionBlocks a X f) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, TileNet (blockLen a (X n)) (f n) ε :=
  (h ε he).mono fun _ hn => hn.tile (le_max_left _ _)

theorem short (h : ProgressionBlocks a X f) (ha : 0 < a) (hx : Tendsto X atTop atTop) :
    ShortBlocks a X f := fun _ he =>
  splice_eventually (tendsto_nat_floor_atTop.comp ((radius_grows ha).comp hx)) he (h.tile he)

theorem stride (h : ProgressionBlocks a X f) (ha : 0 < a) (hx : Tendsto X atTop atTop) :
    StrideBlocks a X f := by
  intro ε he
  have hb : Tendsto (fun n => blockLen a (X n)) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((radius_grows ha).comp hx)
  have hh := (tendsto_natCast_atTop_atTop.comp hb).eventually
    (Real.isLittleO_log_id_atTop.def (by positivity : 0 < ε/4))
  filter_upwards [h ε he,hb.eventually (eventually_gt_atTop 0),hh] with n hn hp hl
  intro i
  apply hn.splice hp _ (logBand_mem.mp i.property).1.pos (band_le_cap i)
  simp only [Function.comp_apply,id_eq,Real.norm_eq_abs,Nat.abs_cast] at hl
  rw [mul_comm]
  exact (le_abs_self _).trans hl

end ProgressionBlocks
end
end Liouville
