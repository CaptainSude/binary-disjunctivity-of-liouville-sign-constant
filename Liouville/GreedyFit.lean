import Liouville.PowerBridge
namespace Liouville.Fit
open Residues Generated OrbitPredictor
noncomputable section
abbrev Row := ℕ → ℝ

def loss (x : ℕ) (a h : Row) := meanOn x (fun t => (a t-h t)^2)

def update (η : ℝ) (h g : Row) : Row := fun t => unitClip (h t + η*g t)

inductive Reach (T : Set Row) (η : ℝ) : ℕ → Row → Prop
  | start (n) : Reach T η n 0
  | step {n h g s} : Reach T η n h → g ∈ T → |s| = η →
      Reach T η (n+1) (update s h g)

theorem Reach.bound {T : Set Row} {η : ℝ} {n : ℕ} {h : Row}
    (r : Reach T η n h) (t : ℕ) : |h t| ≤ 1 := by
  cases r with
  | start => simp
  | step => exact clip_bound _

theorem drop {x : ℕ} (hx : 0 < mass x (x^2)) {a h g : Row}
    (ha : ∀ t, |a t| ≤ 1) (hg : ∀ t, |g t| ≤ 1) (s : ℝ) :
    loss x a (update s h g) ≤ loss x a h -
      2*s*meanOn x (fun t => (a t-h t)*g t) + s^2 := by
  unfold loss
  rw [← mean_mul,← mean_sub,← mean_const hx (s^2),← mean_add]
  apply mean_mono hx
  intro t _
  have hl := clip_lip (h t+s*g t) (a t)
  rw [clip_fixed (ha t),abs_sub_comm,abs_sub_comm (h t+s*g t)] at hl
  have he := pow_le_pow_left₀ (abs_nonneg _) hl 2
  rw [sq_abs,sq_abs] at he
  have hb : g t ^ 2 ≤ 1 := by simpa only [sq_abs] using pow_le_one₀ (abs_nonneg _) (hg t) (n := 2)
  unfold update
  nlinarith [mul_le_mul_of_nonneg_left hb (sq_nonneg s)]

theorem improve {x : ℕ} (hx : 0 < mass x (x^2)) {a h g : Row}
    (ha : ∀ t, |a t| ≤ 1) (hg : ∀ t, |g t| ≤ 1) {η : ℝ} (he : 0 < η)
    (hc : η ≤ score x (a-h) g) :
    ∃ s, |s| = η ∧ loss x a (update s h g) ≤ loss x a h - η^2 := by
  let b := meanOn x (fun t => (a t-h t)*g t)
  change η ≤ |b| at hc
  have hd (s : ℝ) : loss x a (update s h g) ≤ loss x a h - 2*s*b + s^2 :=
    drop hx ha hg s
  rcases le_total 0 b with hp|hp
  · rw [abs_of_nonneg hp] at hc
    exact ⟨η,abs_of_pos he,by nlinarith [hd η]⟩
  rw [abs_of_nonpos hp] at hc
  exact ⟨-η,by simp [abs_of_pos he],by nlinarith [hd (-η)]⟩

theorem fit_or_drop {x : ℕ} (hx : 0 < mass x (x^2)) {a : Row}
    (ha : ∀ t, |a t| ≤ 1) {T : Set Row} (ht : ∀ g ∈ T, ∀ t, |g t| ≤ 1)
    {η : ℝ} (he : 0 < η) (N : ℕ) :
    ∃ h, Reach T η N h ∧ loss x a h ≤ loss x a 0 ∧
      ((∀ g ∈ T, score x (a-h) g < η) ∨ loss x a h ≤ loss x a 0 - N*η^2) := by
  induction N with
  | zero => exact ⟨0,.start _,le_rfl,Or.inr (by simp)⟩
  | succ N ih =>
    obtain ⟨h,r,hl,hd⟩ := ih
    by_cases H : ∀ g ∈ T, score x (a-h) g < η
    · have lift {n : ℕ} {f : Row} (r : Reach T η n f) : Reach T η (n+1) f := by
        induction r with
        | start => exact .start _
        | step _ hg hs ih => exact .step ih hg hs
      exact ⟨h,lift r,hl,Or.inl H⟩
    push_neg at H
    have hnot : ¬ ∀ g ∈ T, score x (a-h) g < η := by simpa using H
    obtain ⟨g,hg,hb⟩ := H
    obtain ⟨s,hs,h'⟩ := improve hx ha (ht g hg) he hb
    refine ⟨_,.step r hg hs,by linarith [sq_nonneg η],Or.inr ?_⟩
    rw [Nat.cast_succ]
    nlinarith [hd.resolve_left hnot]

theorem fit {x : ℕ} (hx : 0 < mass x (x^2)) {a : Row}
    (ha : ∀ t, |a t| ≤ 1) {T : Set Row} (ht : ∀ g ∈ T, ∀ t, |g t| ≤ 1)
    {η : ℝ} (he : 0 < η) {N : ℕ} (hn : 1 < N*η^2) :
    ∃ h, Reach T η N h ∧ loss x a h ≤ loss x a 0 ∧ ∀ g ∈ T, score x (a-h) g < η := by
  obtain ⟨h,r,hl,hd⟩ := fit_or_drop hx ha ht he N
  refine ⟨h,r,hl,hd.resolve_right ?_⟩
  have hu : loss x a 0 ≤ 1 := by
    rw [← mean_const hx 1]
    apply mean_mono hx
    intro t _
    simpa only [Pi.zero_apply,sub_zero,sq_abs] using pow_le_one₀ (abs_nonneg _) (ha t) (n := 2)
  have hp : 0 ≤ loss x a h := by
    rw [← mean_const hx 0]
    exact mean_mono hx (fun _ _ => sq_nonneg _)
  linarith

end
end Liouville.Fit
