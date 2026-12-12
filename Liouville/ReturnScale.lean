import Liouville.ReturnFit
namespace Liouville.Fit
open Filter Topology Residues OrbitPredictor
noncomputable section
variable {X : ℕ → ℕ} {T : ℕ → ℕ → ℕ → Set Row} {m : ℕ}

def SmallAt (S : ∀ a, Scheme X (T a) m) (a : ℕ) (ε : ℝ) :=
  ∀ᶠ n in atTop, ((S a).tiles n).total sign ≤ ε^m

theorem small_default (S : ∀ a, Scheme X (T a) m) (a : ℕ) : SmallAt S a 1 := by
  apply Eventually.of_forall
  intro n
  let D := (S a).tiles n
  letI := D.fj
  rw [one_pow]
  refine le_trans ?_ D.mass
  apply Finset.sum_le_sum
  intro j _
  exact mul_le_of_le_one_right (D.nonneg j)
    (pow_le_one₀ (D.pos j sign) (D.unit j sign 1 (fun t => (sign_abs t).le)))

structure ReturnCancellation (S : ∀ a, Scheme X (T a) m) : Prop where
  inverse : ∀ ζ : ℝ, 0 < ζ → ∃ c ρ, 0 < ρ ∧
    ∀ᶠ a in atTop, ∀ᶠ n in atTop, ((S a).tiles n).Inverse c 1 ζ ρ
  patch : ∀ c e, 0 < e → ∃ d,
    ∀ᶠ a in atTop, ∀ᶠ n in atTop, ((S a).tiles n).Patch c (X n) (T a d n) 1 e
  cancel : ∀ d e, 0 < e → ∀ᶠ a in atTop, ∀ᶠ n in atTop,
    ∀ g ∈ T a d n, score (X n) sign g < e

variable {S : ∀ a, Scheme X (T a) m}

theorem ReturnCancellation.small (h : ReturnCancellation S) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ a in atTop, SmallAt S a ε := by
  obtain ⟨c,ρ,hp,hi⟩ := h.inverse (ε^m/2) (by positivity)
  let e := ε^m*ρ/4
  have hu : 0 < e := by unfold e; positivity
  obtain ⟨d,hd⟩ := h.patch c e hu
  filter_upwards [hi,hd,h.cancel d e hu] with a ha hb hc
  unfold SmallAt
  filter_upwards [ha,hb,hc] with n hn hn' hs
  refine (((S a).tiles n).aggregate zero_lt_one (by positivity) hp hn hn'
    (fun t => (sign_abs t).le) hs).trans ?_
  unfold e
  rw [one_pow]
  field_simp
  linarith

theorem ReturnCancellation.envelope (h : ReturnCancellation S) :
    ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 0) ∧ ∀ a, 0 < u a ∧ SmallAt S a (u a) := by
  classical
  let ok (a j : ℕ) := SmallAt S a (1/((j:ℝ)+1))
  let d (a : ℕ) := Nat.findGreatest (ok a) a
  have hd : Tendsto d atTop atTop := by
    apply tendsto_atTop.2
    intro j
    filter_upwards [eventually_ge_atTop j,h.small (by positivity : 0 < 1/((j:ℝ)+1))] with a ha hh
    exact Nat.le_findGreatest ha hh
  refine ⟨_,tendsto_one_div_add_atTop_nhds_zero_nat.comp hd,fun a => ⟨?_,?_⟩⟩
  · simp only [Function.comp_apply]
    positivity
  exact Nat.findGreatest_spec (P := ok a) (Nat.zero_le a) (by simpa [ok] using small_default S a)

end
end Liouville.Fit
