import Liouville.IntervalTests
namespace Liouville.Interval.Catalog
open Fit Generated Filter Windows
noncomputable section
variable (D : Catalog)

def Products : Prop :=
  ∀ i j, ∃ c, ∀ f ∈ (D.O i).family, ∀ g ∈ (D.O j).family, f*g ∈ (D.O c).family

theorem clipped (i : ℕ) (r : ℝ) :
    ∃ c, ∀ f ∈ (D.O i).family, (fun t => unitClip (r*f t)) ∈ (D.O c).family := by
  obtain ⟨c,h⟩ := D.combine i 0 |r|
  refine ⟨c,fun f hf => ?_⟩
  have hh := h _ (D.zero 0) f hf r rfl
  unfold Fit.update at hh
  simpa using hh

theorem linear (i : ℕ) {r : ℝ} (hr : |r| ≤ 1) :
    ∃ c, ∀ f ∈ (D.O i).family, (fun t => r*f t) ∈ (D.O c).family := by
  obtain ⟨c,h⟩ := D.clipped i r
  refine ⟨c,fun f hf => ?_⟩
  have he (t) : unitClip (r*f t) = r*f t := by
    apply clip_fixed
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) ((D.O i).bounded _ hf t)).trans hr
  simpa only [he] using h f hf

theorem mix (i j : ℕ) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    ∃ c, ∀ f ∈ (D.O i).family, ∀ g ∈ (D.O j).family,
      (fun t => r/(r+s)*f t + s/(r+s)*g t) ∈ (D.O c).family := by
  have hp : 0 < r+s := by positivity
  obtain ⟨a,ha⟩ := D.linear i (r := r/(r+s)) (by
    rw [abs_of_pos (by positivity : 0 < r/(r+s)),div_le_iff₀ hp]; linarith)
  obtain ⟨c,hc⟩ := D.combine j a |s/(r+s)|
  refine ⟨c,fun f hf g hg => ?_⟩
  have he (t) : unitClip (r/(r+s)*f t + s/(r+s)*g t) = r/(r+s)*f t + s/(r+s)*g t := by
    apply clip_fixed
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0 < r/(r+s)),
      abs_of_pos (by positivity : 0 < s/(r+s))]
    apply (add_le_add (mul_le_of_le_one_right (by positivity) ((D.O i).bounded _ hf t))
      (mul_le_of_le_one_right (by positivity) ((D.O j).bounded _ hg t))).trans_eq
    rw [← add_div,div_self hp.ne']
  have hh := hc _ (ha f hf) _ hg (s/(r+s)) rfl
  unfold Fit.update at hh
  simpa only [he] using hh

def HasScale (H : ℕ → ℕ) (v : Rows) :=
  ∃ c r, 0 < (r:ℝ) ∧ ∀ᶠ n in atTop, ∀ q, ∃ f ∈ (D.O c).family,
    ∀ i < H n, v n (q*H n+i) = r*f i

variable {D} {H : ℕ → ℕ} {v w : Rows}

theorem HasScale.add (h : D.HasScale H v) (h' : D.HasScale H w) :
    D.HasScale H (v+w) := by
  obtain ⟨i,r,hr,hv⟩ := h
  obtain ⟨j,s,hs,hw⟩ := h'
  obtain ⟨c,hc⟩ := D.mix i j hr hs
  refine ⟨c,r+s,by positivity,?_⟩
  filter_upwards [hv,hw] with n hn hn'
  intro q
  obtain ⟨f,hf,he⟩ := hn q
  obtain ⟨g,hg,he'⟩ := hn' q
  refine ⟨_,hc _ hf _ hg,fun t ht => ?_⟩
  simp only [Pi.add_apply,he t ht,he' t ht]
  have hp : 0 < r+s := by positivity
  field_simp

theorem HasScale.mul (hp : D.Products) (h : D.HasScale H v) (h' : D.HasScale H w) :
    D.HasScale H (v*w) := by
  obtain ⟨i,r,hr,hv⟩ := h
  obtain ⟨j,s,hs,hw⟩ := h'
  obtain ⟨c,hc⟩ := hp i j
  refine ⟨c,r*s,by positivity,?_⟩
  filter_upwards [hv,hw] with n hn hn'
  intro q
  obtain ⟨f,hf,he⟩ := hn q
  obtain ⟨g,hg,he'⟩ := hn' q
  refine ⟨_,hc _ hf _ hg,fun t ht => ?_⟩
  simp only [Pi.mul_apply,he t ht,he' t ht]
  ring

end
end Liouville.Interval.Catalog
