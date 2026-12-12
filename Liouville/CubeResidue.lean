import Liouville.CubeTrace
namespace Liouville.Interval
open Fit Finset Residues
noncomputable section
variable {x W r p d : ℕ} (j : Index x W)

theorem multiple_digit (hr : 0 < r) (hp : 0 < p) (lo : ℤ) :
    ∃ t : Fin p, ∀ n : ℕ,
      ((r*p:ℕ):ℤ) ∣ expandCoord lo (⟨0,hr⟩ : Fin r) n ↔ n % p = t.val := by
  obtain ⟨t,ht⟩ := CellFrame.grid_digit hp (Nat.coprime_one_right p) (lo/r) (0 : Fin 1)
  refine ⟨t,fun n => ?_⟩
  rw [← ht]
  simp only [expandCoord,anchor,Fin.val_zero,Nat.cast_one,Nat.cast_zero,zero_add,Int.ediv_one,
    one_mul,Nat.cast_mul,← mul_add]
  exact mul_dvd_mul_iff_left (by positivity : (r:ℤ) ≠ 0)

theorem multiple_vector (hr : 0 < r) (hp : 0 < p) (d : ℕ) :
    ∃ t : BlockPoint (d+1) p, ∀ n : CellPoint d W r,
      ∀ hn : (returnFrame j d hr).inside n,
      onGrid j (r*p) ((returnFrame j d hr).cube n hn) ↔
        ∀ i, (n i).val % p = (t i).val := by
  obtain ⟨u,hu⟩ := multiple_digit hr hp (first j)
  obtain ⟨v,hv⟩ := multiple_digit hr hp (-(W:ℤ))
  let F := returnFrame j d hr
  refine ⟨Fin.cases u (fun _ => v),fun n hn => ?_⟩
  have h₁ : r*p ∣ first j + (F.cube n hn).val.1.val + 1 ↔ (n 0).val % p = u.val := by
    rw [← hu]
    change _ ↔ ((r*p:ℕ):ℤ) ∣ F.base n
    rw [← F.cube_base n hn,Int.natCast_dvd_natCast,origin,one_mul]
    rfl
  have h₂ (i : Fin d) : ((r*p:ℕ):ℤ) ∣ ((F.cube n hn).val.2 i).val ↔
      (n i.succ).val % p = v.val := hv _
  constructor
  · rintro ⟨hb,hs⟩ i
    cases i using Fin.cases with
    | zero => exact h₁.mp hb
    | succ i => simpa using (h₂ i).mp (hs i)
  intro h
  exact ⟨h₁.mpr (h 0),fun i => (h₂ i).mpr (by simpa using h i.succ)⟩

end
end Liouville.Interval
