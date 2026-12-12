import Liouville.PowerProbe
namespace Liouville.Generated.Basis
open Windows Filter Topology Residues
noncomputable section
variable (B : Basis) (hm : MertensInput) (d : ℕ → ℕ)

def moment (p : ℕ) (w : B.data.W.rows) (n : ℕ) :=
  meanOn (B.data.W.X n) (fun t => |w.val n t|^(2*p+2))

theorem moment_dense (i p : ℕ) (u : B.data.W.rows) {δ : ℝ} (hd : 0 < δ) :
    ∃ m r, let w := B.approxRow hm d (i+1) m r
           ‖B.target hm d i u - B.data.W.space.inc w‖ < δ ∧
           ∀ᶠ n in (along : Filter ℕ), B.moment p w n ≤
             1 + 2^(2*p+2)*B.moment p u n := by
  let I := B.data.W.space.inc
  let y := B.target hm d i u
  obtain ⟨a,s,hs⟩ := B.target_dense hm d i u (show 0 < δ/4 by positivity)
  let x := B.approxRow hm d (i+1) a s
  let R : ℚ := |s|+1
  have hR : 0 < (R:ℝ) := by unfold R; positivity
  have hx (n t) : |x.val n t| ≤ (R:ℝ) := by
    change |(s:ℝ) * (B.generator d (i+1) a).val (B.family.chosen.φ n) t| ≤ (R:ℝ)
    rw [abs_mul]
    apply (mul_le_of_le_one_right (abs_nonneg _) (B.generator_mem d (i+1) a _ t)).trans
    simp [R]
  let C := 2*(R:ℝ)^(2*p+1)
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨e,q,hq⟩ := B.target_dense hm d i u (lt_min (show 0 < δ/4 by positivity) (one_div_pos.mpr hC))
  let v := B.approxRow hm d (i+1) e q
  obtain ⟨b,hb⟩ := B.recut hm d (i+1) e q R
  let w := B.approxRow hm d (i+1) b R
  have hw (n t) : w.val n t = cap R (v.val n t) := congrArg (fun z => (R:ℝ)*z) (hb n t)
  refine ⟨b,R,?_,?_⟩
  · have he : ‖I w - I x‖ ≤ ‖I v - I x‖ := by
      rw [← map_sub,← map_sub]
      apply B.data.W.norm_mono
      intro n t
      change |w.val n t-x.val n t| ≤ |v.val n t-x.val n t|
      rw [hw]
      exact cap_dist hR (hx n t)
    change ‖y - I w‖ < δ
    have h₁ : ‖y - I x‖ < δ/4 := hs
    have h₂ : ‖y - I v‖ < δ/4 := (lt_min_iff.mp hq).1
    have triangle (a b c : B.data.W.space.H) : ‖a-c‖ ≤ ‖a-b‖ + ‖b-c‖ := by
      simpa only [dist_eq_norm] using dist_triangle a b c
    have h₃ := triangle (I v) y (I x)
    rw [norm_sub_rev (I v) y] at h₃
    rw [norm_sub_rev]
    linarith [triangle (I w) (I x) y,norm_sub_rev (I x) y]
  · filter_upwards [B.probe_small hm d i b (2*p) u v (lt_min_iff.mp hq).2] with n hn
    let z := B.data.plain hm (B.probe d (i+1) b (2*p))
    have hz : C * B.data.W.pair (v-u) z n ≤ 1 :=
      (le_div_iff₀' hC).mp ((le_abs_self _).trans hn.le)
    apply le_trans _ (add_le_add hz (le_refl (2^(2*p+2)*B.moment p u n)))
    unfold moment Windows.pair
    rw [← mean_mul,← mean_mul,← mean_add]
    apply mean_mono (B.data.W.positive n)
    intro t _
    have he : z.val n t = unitClip (v.val n t / (R:ℝ))^(2*p+1) :=
      congrArg (fun a : ℝ => a^(2*p+1)) (hb n t)
    rw [hw,he,← mul_pow]
    exact cap_power hR _ _ p

end
end Liouville.Generated.Basis
