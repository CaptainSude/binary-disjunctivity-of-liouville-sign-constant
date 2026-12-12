import Liouville.PrimeGrid
namespace Liouville.Interval
open Fit Windows Filter Topology Residues
noncomputable section
variable {a ε C τ b E : ℝ} {X Y : ℕ → ℕ} {φ : ℕ → ℕ} {m r d : ℕ}

theorem cast_ready {U : ℕ → ℕ → Set Row} (D : WindowsModel X U m) (h : m = r+1)
    (n : ℕ) (f : Row) (hr : Ready (D.model n).tiles f b ε C τ E) :
    let D' : WindowsModel X U (r+1) := h ▸ D
    Nonempty (Grid (D'.model n).tiles f b ε C τ E) := by
  subst m
  exact hr

theorem prime_windows (hm : MertensInput) (ha : 0 < a) (A : Schedule a Y)
    (hφ : StrictMono φ) (hy : ∀ n, 2 ≤ Y (φ n)) (hgrows : Tendsto (Y ∘ φ) atTop atTop)
    (i : ℕ) (hd : 0 < d) (hi : A.D.Inverse d) (h : 2^d = r+1)
    (s : ∀ n, Finset (Band a (Y (φ n)))) (f g : ℕ → Row)
    (hg : ∀ n t, |g n t| ≤ 1) (he : 0 < ε) (hc : 0 ≤ C) (ht : 0 < τ)
    (hdir : ∀ᶠ n in (along : Filter ℕ), OnStrides (s n) (A.length i (φ n)) d (g n) (ε/2) C)
    (hcomp : ∀ᶠ n in (along : Filter ℕ), Compare (s n) (A.length i (φ n)) d (f n) τ) :
    let D : WindowsModel (Y ∘ φ) (fun c n => A.menus.menu i c (φ n)) (r+1) :=
      h ▸ A.windows hφ hy i hd hi
    ∀ᶠ n in (along : Filter ℕ), power (Y (φ n)) (2*r+2) (f n) ≤ residualCost (2*r+2) →
      Nonempty (Grid (D.model n).tiles (f n)
        (meanOn (Y (φ n)) (fun t => f n t * groupLift (s n) (g n) t))
        ε (2*C) τ (budget (2*r+2))) := by
  let q := 2*r+2
  have hq : 4 ≤ q := by
    have hl := Nat.pow_le_pow_right (by decide : 0 < 2) hd
    unfold q
    omega
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hm' := ((bandMass_limit hm ha).comp hgrows).eventually (lt_mem_nhds hp)
  have hl : Tendsto (fun n => blockLen a (Y (φ n))) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((radius_grows ha).comp hgrows)
  have hw := hφ.tendsto_atTop.eventually (A.narrow i (5*(budget q/τ)) τ
    (mul_pos (by norm_num) (div_pos (budget_pos q) ht)) ht)
  have hfilt : (along : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  filter_upwards [hm'.filter_mono hfilt,hw.filter_mono hfilt,
    (hl.eventually (eventually_ge_atTop 1)).filter_mono hfilt,
    (hφ.tendsto_atTop.eventually (A.long i)).filter_mono hfilt,
    (hgrows.eventually (group_powers hm ha 4)).filter_mono hfilt,
    (hgrows.eventually (group_powers hm ha 2)).filter_mono hfilt,hdir,hcomp]
    with n hz hwidth hb hlong h₄ h₂ h₁ h₃
  intro hf
  have hs := (Nat.le_mul_of_pos_right (strideCap a (Y (φ n))) hb).trans hlong
  exact cast_ready (A.windows hφ hy i hd hi) h n (f n)
    (ready (s n) (hy n) (A.pos i (φ n)) hd A.D hz hq ht hwidth hs (f n) (g n) hf
      (h₄ _ _ (hg n)) (h₂ _ (fun _ => 1) (fun _ => by norm_num)) he hc h₁ h₃)

end
end Liouville.Interval
