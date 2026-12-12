import Liouville.StrongClosureApply
namespace Liouville.Tower.Closure
open Finset
noncomputable section
variable {G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
variable {N d M a b p q r s : ℕ} {ρ B t L : ℝ} {coord : G → Fin d → ℝ}
variable {X Y Z E F R S : ℝ → G}

open Liouville.Collision (cost)
variable {R' D u : ℝ}

def enlarged (B D : ℝ) (N : ℕ) := cost 1 (D*((N:ℝ)+1)+N) N B

omit [Group G] in
theorem enlarge_box (hp : Poly coord N E) (hB : 0 ≤ B) (hL : 0 < L) (hD : 0 ≤ D)
    (hb : ∀ y, |y-t| ≤ L → ∀ i, |coord (E y) i| ≤ B) :
    ∀ y, |y-t| ≤ L*D → ∀ i, |coord (E y) i| ≤ enlarged B D N := by
  intro y hy i
  obtain ⟨f,hf,he⟩ := hp i
  rw [he]
  have hs : 0 < L/((N:ℝ)+1) := by positivity
  refine (variation hf hs (by positivity : 0 ≤ D*((N:ℝ)+1)) hB
    (t:=t) (x:=y) ?_ ?_).1
  · intro x hx
    rw [div_mul_cancel₀ _ (by positivity)] at hx
    rw [← he]
    exact hb x hx i
  rw [mul_comm D,← mul_assoc,div_mul_cancel₀ _ (by positivity)]
  exact hy

omit [Group G] in
theorem OnWindows.wide (h : OnWindows coord N B R' L t u E)
    (hB : 0 ≤ B) (hL : 0 < L) (hR : 0 < R') (hD : 0 ≤ D) :
    ∀ y, |y-t| ≤ L/(2*R')*D ∨ |y-u| ≤ L/(2*R')*D →
      ∀ i, |coord (E y) i| ≤ enlarged B D N := by
  intro y hy
  rcases hy with ha|ha
  · exact enlarge_box h.1 hB (by positivity : 0 < L/(2*R')) hD
      (fun x hx => h.2 x (Or.inl hx)) y ha
  exact enlarge_box h.1 hB (by positivity : 0 < L/(2*R')) hD
    (fun x hx => h.2 x (Or.inr hx)) y ha

omit [Group G] in
theorem OnWindows.original (h : OnWindows coord N B R' L t u E)
    (hB : 0 ≤ B) (hL : 0 < L) (hR : 0 < R') (hp : R' ≤ (p:ℝ)) (hq : R' ≤ (q:ℝ)) :
    ∀ y, |y-t| ≤ L/q ∨ |y-u| ≤ L/p →
      ∀ i, |coord (E y) i| ≤ enlarged B 2 N := by
  intro y hy
  apply h.wide hB hL hR (by norm_num : (0:ℝ) ≤ 2)
  rw [mul_comm 2 R',← div_div,div_mul_cancel₀ _ (by norm_num)]
  exact hy.imp
    (fun ht => ht.trans (div_le_div_of_nonneg_left hL.le hR hq))
    (fun hu => hu.trans (div_le_div_of_nonneg_left hL.le hR hp))
end
end Liouville.Tower.Closure
