import Liouville.SliceExtraction
import Liouville.Splice
namespace Liouville.Residues
open Finset Filter Topology
noncomputable section

theorem net_window {I : Type} [Fintype I] [DecidableEq I] {p : I → ℕ}
    {x B j : ℕ} {ε : ℝ} (he : 0 < ε) (hx : 0 < mass x (x^2))
    (hb : BandSize p B j) (hc : ∀ i l, i ≠ l → Nat.Coprime (p i) (p l))
    (hp : 1/((x:ℝ)+1) * (∏ i, p i : ℕ) ≤ mass x (x^2)*ε)
    (hs : 1/(B:ℝ) ≤ ε) {g : ℕ → ℝ} (hg : ∀ t, |g t| ≤ 1) (hn : NetAt B g ε) :
    Nonempty (CodedWindow j (meanOn x (single p j g)) (2*ε)) := by
  obtain ⟨N,net,hnet,hclose,hcost⟩ := hn
  choose code hcode using hclose
  have hN : 0 < (N:ℝ) := by exact_mod_cast Fin.pos (code 0)
  let A : Book I (Fin N) B :=
    { prior := fun _ => 1/N
      pos := fun _ => by positivity
      total := by simp [hN.ne']
      label := net
      small := hnet
      test := fun i => countTest p j i.val
      bounded := fun _ _ => count_bound p hb.pos _ _ _ }
  have hB : 0 < B := by have := hb.length; omega
  refine ⟨⟨I,Fin N,B,x,x^2,p,A,code,hb.pos,hc,hb.short,hB,fun _ _ => rfl,hx,
    ?_,by linarith,hb.collision.trans (by linarith),by linarith [mul_pos hx he],?_⟩⟩
  · have heq (t : ℕ) : A.price (code t) = Real.log N / B := by simp [Book.price,A]
    simp_rw [heq]
    unfold weightedSum mass
    rw [← sum_mul]
    apply mul_le_mul_of_nonneg_left (by linarith) hx.le
  · have ht := score_error p hb.pos hb.short hB A j (fun _ _ => rfl) g hg code ε hcode x (x^2)
    have hshift := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hb.product)
      (by positivity : 0 ≤ 1/((x:ℝ)+1))).trans hp
    rw [meanOn,abs_sub_comm,← sub_div,abs_div,abs_of_pos hx,div_le_iff₀ hx]
    linarith

theorem log_windows (hm : MertensInput) {a : ℝ} (ha : 0 < a) (hu : 8*a < 1)
    (j : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ∀ g : ℕ → ℝ, (∀ t, |g t| ≤ 1) → NetAt (blockLen a x) g ε →
      Nonempty (CodedWindow j (meanOn x (single (bandPrimes (radius a x)) j g)) (2*ε)) := by
  have hb : Tendsto (blockLen a) atTop atTop := tendsto_nat_floor_atTop.comp (radius_grows ha)
  have hs : Tendsto (fun x => 1/(blockLen a x:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hb)
  filter_upwards [(radius_grows ha).eventually (logBand_size hm j),
    (tendsto_order.mp hs).2 ε he,(tendsto_order.mp (band_period hu)).2 (ε/2) (by positivity),
    eventually_ge_atTop 2] with x hband hsize hp hx
  have hmass := harm_lower hx
  exact fun _ hg hn => net_window he (by linarith) hband (band_coprime _)
    (hp.le.trans (by linarith [mul_le_mul_of_nonneg_right hmass he.le])) hsize.le hg hn

end
end Liouville.Residues
