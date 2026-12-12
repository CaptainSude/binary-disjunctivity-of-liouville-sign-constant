import Liouville.AppliedMargin
namespace Liouville.Residues
open Filter Topology
noncomputable section

/-- Simultaneous data before selecting the common differences. -/
structure RemoteStage (X : ℕ → ℕ) where
  stable : StableWindows X
  predictor : RemoteBias stable
  d : Honest X
  maximal : Honest.value stable d = Honest.best stable
  rate : ∀ ε : ℝ, 0 < ε → ∀ᶠ a : ℕ in atTop, ∀ᶠ n in atTop,
    entropy (X n) ((X n)^2) (labels (d.tape n) a) ≤ a*ε

variable {X : ℕ → ℕ}

theorem remote_stage (hx : Tendsto X atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Nonempty (RemoteStage (X ∘ φ)) := by
  obtain ⟨ψ,p,hψ,hp⟩ := extract_laws hx
  obtain ⟨θ,hθ,he⟩ := past_zero_rate (hx.comp hψ.tendsto_atTop)
  let φ := ψ ∘ θ
  have hm : StrictMono φ := hψ.comp hθ
  have S : StableWindows (X ∘ φ) :=
    ⟨hx.comp hm.tendsto_atTop,fun k z => ⟨p ⟨k,z⟩,(hp k z).comp hθ.tendsto_atTop⟩⟩
  obtain ⟨d,hd⟩ := Honest.attain S
  obtain ⟨B⟩ := S.remote_bias
  exact ⟨φ,hm,⟨⟨S,B,d,hd,he d.tape d.past⟩⟩⟩

theorem RemoteStage.choose_threshold (R : RemoteStage X) {ε b : ℝ}
    (he : 0 < ε) (hb : 0 < b) :
    ∃ η : ℝ, 0 < η ∧ η < b ∧ η < 1/2 ∧ η < Honest.allowance R.stable R.maximal he ∧
      ContinuousAt R.predictor.F η ∧ PastApprox X (predictions R.predictor.A η) ∧
      ∀ᶠ n in atTop, leakage (X n) (predictions R.predictor.A η n) (R.d.tape n) < ε := by
  have hδ : 0 < Honest.allowance R.stable R.maximal he :=
    (Honest.robust R.stable R.maximal he).choose_spec.1
  obtain ⟨η,hη,hs,hc⟩ := R.predictor.threshold (lt_min hb (lt_min
    (show (0:ℝ) < 1/2 by norm_num) hδ))
  obtain ⟨hu,hv⟩ := lt_min_iff.mp hs
  obtain ⟨hh,ha⟩ := lt_min_iff.mp hv
  have hp := R.predictor.past hh hc
  exact ⟨η,hη,hu,hh,ha,hc,hp,calibrated_leakage R.stable R.maximal he hη ha _
    hp (R.predictor.calibration η)⟩

end
end Liouville.Residues
