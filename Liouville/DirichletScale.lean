import Liouville.DirichletEstimate
namespace Liouville.DirichletBounds
open Finset Filter Topology Spectrum Characters ArithmeticFunction Explicit
noncomputable section
variable {q : ℕ} (χ : DirichletCharacter ℂ q)

open Sliding Sieve

theorem plentiful (h : PsiEstimate) :
    ∀ᶠ P : ℝ in atTop, ∀ Q : Finset ℕ, Full Q P → P ≤ 4*Real.log P*Q.card := by
  obtain ⟨c,d,hc,he⟩ := h.formula
  obtain ⟨r,hr⟩ := eventually_atTop.1 he
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop r,
    eventually_ge_atTop (Real.log (2+|(0:ℝ)|)^d),
    (tendsto_rpow_neg_atTop hc).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/6))]
    with P hp h₁ h₂ h₃
  intro Q hq
  exact lower_card hp hc hq h₃.le (fun x hx _ => hr x (h₁.trans hx) 0 (h₂.trans hx))

theorem band_lower {H j : ℕ} {a : ℝ} {Q : Finset ℕ} (hh : 0 < H)
    (ht : 2 ≤ (H:ℝ)^(a/2)) (h : Q ∈ menu (whole H a (1/4)))
    (hj : ∀ p : ℕ, p ∈ Q ↔ Nat.Prime p ∧ 2^j ≤ p ∧ p < 2^(j+1)) :
    (H:ℝ)^(a/2) ≤ (↑(2^j:ℕ):ℝ) ∧ Full Q (↑(2^j:ℕ):ℝ) := by
  classical
  have hf : Full Q (↑(2^j:ℕ):ℝ) := by
    intro p
    rw [hj,pow_succ,mul_comm (2^j)]
    norm_cast
  refine ⟨?_,hf⟩
  have hn : Q.Nonempty := by
    obtain ⟨r,hr,rfl⟩ := mem_image.mp h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
    exact ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  obtain ⟨p,hp⟩ := hn
  have hw : p ∈ (menu (whole H a (1/4))).biUnion id := mem_biUnion.mpr ⟨Q,h,hp⟩
  rw [menu_union] at hw
  have hb := ((pool_mem.mp (mem_filter.mp hw).1).2.1).trans ((hf p).mp hp).2.2
  rw [← add_halves a,Real.rpow_add (by positivity)] at hb
  nlinarith
end
end Liouville.DirichletBounds
