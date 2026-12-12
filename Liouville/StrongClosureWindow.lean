import Liouville.StrongClosureShift
namespace Liouville.Tower.Closure
open Finset
noncomputable section
variable {G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
variable {N d M a b p q r s : ℕ} {ρ B t L : ℝ} {coord : G → Fin d → ℝ}
variable {X Y Z E F R S : ℝ → G}

open Replicate ClusterPack
open scoped Classical
variable {I : Type} {D : Network ℝ I G} {U : State D P Γ}
  {Pr : Finset ℕ} {k K H Y₀ : ℕ} {R' C B₀ : ℝ}
  {A T : Point → Point → Prop} {x y z : Point}

variable {W u v : ℝ}

theorem wide_arg (hr : 0 < R') (hp : R' ≤ (p:ℝ)) (hl : 0 < L) (hw : 0 ≤ W)
    (ht : |p*t-u*L| ≤ W*L) :
    |t-u*L/p| ≤ L/(2*R')*(2*W) := by
  have hp' := hr.trans_le hp
  apply le_of_mul_le_mul_left _ hp'
  rw [← abs_of_pos hp',← abs_mul,abs_of_pos hp',mul_sub,mul_div_cancel₀ _ hp'.ne']
  refine ht.trans ?_
  have hh := mul_le_mul_of_nonneg_right hp (show 0 ≤ L/(2*R')*(2*W) by positivity)
  exact le_trans (by field_simp; exact le_rfl) hh

def box (coord : G → Fin d → ℝ) (B : ℝ) (g : G) := ∀ i, |coord g i| ≤ B

omit [Group G] in
theorem scaled_arg (hr : 0 < R') (hp : R' ≤ (p:ℝ)) (hl : 0 < L) (hw : 0 ≤ W)
    (ht : |q*t-u*L| ≤ W*L) (hb : 0 ≤ B)
    (he : OnWindows coord N B R' L (u*L/p) v E) :
    box coord (enlarged B (2*W) N) (E ((q:ℝ)*(p:ℝ)⁻¹*t)) := by
  apply he.wide hb hl hr (by positivity : (0:ℝ) ≤ 2*W) _ (Or.inl _)
  apply wide_arg hr hp hl hw
  rw [show (p:ℝ)*(q*(p:ℝ)⁻¹*t) = (q:ℝ)*t by field_simp [(hr.trans_le hp).ne']]
  exact ht

omit [Group G] in
theorem OnWindows.symm (h : OnWindows coord N B R' L u v E) :
    OnWindows coord N B R' L v u E :=
  ⟨h.1,fun t ht => h.2 t ht.symm⟩

def ViaChart (coord : G → Fin d → ℝ) (B₀ B : ℝ) :=
  ∀ a b, box coord B₀ a → (box coord B₀ b ∨ box coord B₀ b⁻¹) → box coord B (a * b)

structure Atlas (U : State D P Γ) (coord : G → Fin d → ℝ) (N : ℕ) : Prop where
  sys : System P Γ
  path : ∀ x ∈ U.A.verts, U.current x ∈ P
  poly : ∀ E ∈ P, Poly coord N E

theorem Atlas.error (a : Atlas U coord N)
    {x y : ℝ} (hx : x ∈ U.A.verts) (hy : y ∈ U.A.verts)
    (he : Edge P Γ U.M p q E (U.current x) (U.current y)) : E ∈ P := by
  obtain ⟨hp,hq,v,hv,h⟩ := he
  have ht := a.sys.closed _ (a.path _ hx) (q:ℝ) (by positivity)
  rw [h] at ht
  have hu := P.mul_mem (P.mul_mem ht (P.inv_mem hv.1))
    (P.inv_mem (a.sys.closed _ (a.path _ hy) (p:ℝ) (by positivity)))
  simpa only [mul_assoc,mul_inv_cancel,mul_one] using hu

theorem viaBounds (geo : Window U.A.verts Pr R' Y₀)
    (hl : 0 < L) (hb : 0 ≤ B₀) (hc : 2*C ≤ H*R')
    (a : Atlas U coord N) (chart : ViaChart coord (enlarged B₀ (2*(2+H)) N) B) :
    ViaBounds U Pr coord N B₀ B R' L C := by
  intro x hx y hy z hz h₁ h₂ E F hE hF
  have hd : near (H*R') x z := (via_displacement h₁ h₂).trans hc
  have hq := (geo.band _ (mem_product.mp hy).2).1
  have hr : 0 < z.2 := hF.elim (fun h => h.2.2.1) (fun h => h.2.1)
  have hEp := a.error (mem_product.mp hx).1 (mem_product.mp hy).1 hE.2
  have hFp : F ∈ P := by
    rcases hF with h|h
    · exact a.error (mem_product.mp hy).1 (mem_product.mp hz).1 h.2
    simpa using P.inv_mem (a.error (mem_product.mp hz).1 (mem_product.mp hy).1 h.2)
  constructor
  · have h₃ := hE.2.1
    have h₄ := hE.2.2.1
    exact a.poly _ (a.sys.closed _ (P.mul_mem
      (a.sys.closed _ hEp (z.2:ℝ) (by positivity))
      (a.sys.closed _ hFp (x.2:ℝ) (by positivity))) (y.2:ℝ)⁻¹ (by positivity))
  intro t ht
  obtain ⟨ha,hd'⟩ := both_slopes geo hl hx hz hd ht
  have hw : (0:ℝ) ≤ 2+H := by positivity
  have hj := scaled_arg geo.positive hq hl hw ha hb hE.1
  have hk := chart _ (F ((x.2:ℝ)*(y.2:ℝ)⁻¹*t)) hj (hF.imp
    (fun h => scaled_arg geo.positive hq hl hw hd' hb h.1.symm)
    (fun h => scaled_arg geo.positive hq hl hw hd' hb h.1))
  simp only [mul_assoc] at hk
  exact hk
end
end Liouville.Tower.Closure
