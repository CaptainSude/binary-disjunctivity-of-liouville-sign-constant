import Liouville.StepBox

namespace Liouville.Residues
open Filter Topology Finset
noncomputable section

variable {X L : ℕ → ℕ} {d : ℕ}

theorem lattice (v : Fin d → ℤ) (hv : ∀ i, v i ≠ 0) {W : ℕ} (hw : 0 < W) (M : ℕ) :
    ∃ K ≥ M, ∃ u : Fin d → ℤ, ∀ i, (K:ℤ) + v i * (W:ℤ) * u i = 0 := by
  let D := ∏ i, (v i).natAbs
  have hd : 0 < D := prod_pos (fun i _ => Int.natAbs_pos.mpr (hv i))
  let K := M * (D*W)
  have h (i) : v i ∣ (D:ℤ) := by
    apply Int.natAbs_dvd.mp
    exact_mod_cast (dvd_prod_of_mem (fun j => (v j).natAbs) (mem_univ i))
  choose b hb using h
  refine ⟨K,Nat.le_mul_of_pos_right M (by positivity),fun i => -(M:ℤ)*b i,?_⟩
  intro i
  unfold K
  push_cast
  rw [hb i]
  ring

def boxMoves (hx : Tendsto X atTop atTop) (hl : Tendsto L atTop atTop)
    (K : ℕ) (u : Fin d → ℤ) : Directions (originBox hx hl) K d where
  move i a z := (z.1+K*a,z.2+u i*a)
  inc _ _ _ := rfl
  commute i j a b z := by
    dsimp only
    rw [add_right_comm _ (K*b),add_right_comm _ (u j * (b:ℤ))]
  invariant i a := box_translate hx hl _ _

def linearInputs (hx : Tendsto X atTop atTop) (hl : Tendsto L atTop atTop)
    (v : Fin d → ℤ) (W K : ℕ) (u : Fin d → ℤ)
    (hu : ∀ i, (K:ℤ) + v i * (W:ℤ) * u i = 0) (b : ℕ → ℤ)
    (f : Fin d → ℕ → ℤ → ℝ) (hf : ∀ i n j, |f i n j| ≤ 1) :
    Inputs (boxMoves hx hl K u) where
  F i n z := f i n ((z.1:ℤ) + v i * (b n + W*z.2))
  unit i n _ := hf i n _
  fixed i a n z := by
    dsimp only [boxMoves]
    apply congrArg (f i n)
    push_cast
    linear_combination (a:ℤ) * hu i

namespace RemoteBias
variable {S : StableWindows X} (B : RemoteBias S)

/-- Prime divisibility restrictions can be kept fixed by working separately
in progressions of fixed stride W. The start b and bounded inputs may vary. -/
theorem linear_forms (hl : Tendsto L atTop atTop) (v : Fin d → ℤ)
    (hv : ∀ i, v i ≠ 0) {W : ℕ} (hw : 0 < W) (b : ℕ → ℤ)
    (f : Fin d → ℕ → ℤ → ℝ) (hf : ∀ i n j, |f i n j| ≤ 1) :
    Tendsto (fun n => boxMean (X n) (L n) (fun z =>
      B.R n z.1 * ∏ i, f i n ((z.1:ℤ) + v i * (b n + W*z.2)))) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨M,hM⟩ := eventually_atTop.1 (B.directions_small (Z := ℕ × ℤ) d he)
  obtain ⟨K,hK,u,hu⟩ := lattice v hv hw M
  have h := hM K hK _ _ (linearInputs S.grow hl v W K u hu b f hf)
  filter_upwards [h,box_eventual S.grow hl] with n hn hm
  rw [hm] at hn
  rw [Real.dist_eq,sub_zero]
  exact hn

end RemoteBias
end
end Liouville.Residues
