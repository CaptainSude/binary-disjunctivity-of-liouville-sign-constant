import Liouville.RealTable
namespace Liouville
open Filter Topology Finset Residues.Cyclic Generated
noncomputable section

theorem log_overhead (M : ℕ) (hM : 0 < M) (d : ℕ) {C : ℝ} (hc : 0 < C) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ B : ℕ in atTop, ∀ N : ℕ, 0 < N → Real.log N ≤ C*Real.log B →
      Real.log ((M:ℝ)*N^d) ≤ K*Real.log B := by
  have hm : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast hM)
  refine ⟨Real.log M + d*C + 1,by positivity,?_⟩
  filter_upwards [(Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (eventually_ge_atTop 1)] with B hb
  change 1 ≤ Real.log B at hb
  intro N hn hl
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]
  nlinarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) d),
    mul_le_mul_of_nonneg_left hb hm]

def OrbitClass.tables (O : OrbitClass) (d : ℕ) : OrbitClass where
  family := {f | ∃ (p : Table d) (g : Fin d → ℕ → ℝ), (∀ i, g i ∈ O.family) ∧
    f = fun n => realTable p (fun i => g i n)}
  bounded := by
    rintro _ ⟨p,g,_,rfl⟩ t
    exact clip_bound _
  progression := by
    rintro _ ⟨p,g,hg,rfl⟩ u s hs
    exact ⟨p,fun i t => g i (u+s*t),fun i => O.progression _ (hg i) u s hs,rfl⟩
  nets := by
    intro ε he
    let δ := ε/(2*(d+1:ℝ))
    have hd : 0 < δ := by unfold δ; positivity
    obtain ⟨C,hC,h⟩ := O.nets δ hd
    obtain ⟨K,hK,hk⟩ := log_overhead (Fintype.card (Table d)) Fintype.card_pos d hC
    refine ⟨K,hK,?_⟩
    filter_upwards [h,hk] with B hB ht
    obtain ⟨N,hN,hl,F,hu,hf⟩ := hB
    let Z := Table d × (Fin d → Fin N)
    let e := Fintype.equivFin Z
    haveI : Nonempty (Fin N) := ⟨⟨0,hN⟩⟩
    refine ⟨Fintype.card Z,Fintype.card_pos,?_,fun r j =>
      realTable (e.symm r).1 (fun i => F ((e.symm r).2 i) j),fun _ _ => clip_bound _,?_⟩
    · rw [show Fintype.card Z = Fintype.card (Table d)*N^d by
        simp only [Z,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin],
        Nat.cast_mul,Nat.cast_pow]
      exact ht _ hN hl
    rintro _ ⟨p,g,hg,rfl⟩
    choose r hr using fun i => hf _ (hg i)
    refine ⟨e (p,r),fun j => ?_⟩
    simp only [Equiv.symm_apply_apply]
    apply (table_lip _ _ _).trans
    have hb : (∑ i, |F (r i) j-g i j.val|) ≤ d*δ := by
      simpa only [card_univ,Fintype.card_fin,nsmul_eq_mul] using
        sum_le_card_nsmul univ (fun i => |F (r i) j-g i j.val|) δ (fun i _ => hr i j)
    have hx : δ*(2*(d+1:ℝ)) = ε := div_mul_cancel₀ _ (by positivity)
    unfold gap
    linarith

end
end Liouville
