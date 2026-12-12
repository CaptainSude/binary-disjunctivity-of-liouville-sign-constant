import Liouville.CellBridge

namespace Liouville.Interval
noncomputable section
variable {M T d : ℕ}

def cellSide (T M : ℕ) := 2*T/M+2
def anchor (lo : ℤ) (r : Fin M) : ℤ := r.val + M * (lo / M)
def expandCoord (lo : ℤ) (r : Fin M) (n : ℕ) : ℤ := anchor lo r + M*n

theorem expand_mod (lo : ℤ) (r : Fin M) (n : ℕ) :
    expandCoord lo r n % M = r.val := by
  rw [expandCoord,anchor,Int.add_mul_emod_self_left,Int.add_mul_emod_self_left]
  exact Int.emod_eq_of_lt (by omega) (by omega)

theorem expand_inj (lo : ℤ) (r : Fin M) : Function.Injective (expandCoord lo r) := by
  intro i j he
  unfold expandCoord at he
  exact Int.ofNat_inj.mp (mul_left_cancel₀ (by have := r.isLt; omega : (M:ℤ) ≠ 0) (add_left_cancel he))

theorem expand_exists {lo z : ℤ} (r : Fin M) (hl : lo ≤ z)
    (hu : z ≤ lo + 2*T) (hr : z % M = r.val) :
    ∃ n : Fin (cellSide T M), expandCoord lo r n.val = z := by
  have hm : 0 < (M:ℤ) := by omega
  let q := z / M - lo / M
  have hq : 0 ≤ q := sub_nonneg.mpr (Int.ediv_le_ediv hm hl)
  have he : anchor lo r + M*q = z := by
    unfold q anchor
    rw [mul_sub,← hr]
    linarith [Int.emod_add_mul_ediv z M]
  have ht : (2:ℤ)*T < (M:ℤ)*(((2*T/M:ℕ):ℤ)+1) := by
    exact_mod_cast Nat.lt_mul_div_succ (2*T) (by omega : 0 < M)
  have ha : lo < anchor lo r + M := by
    unfold anchor
    have := Int.emod_lt_of_pos lo hm
    have := Int.emod_add_mul_ediv lo M
    omega
  have hb : q < (cellSide T M:ℤ) := by
    apply lt_of_mul_lt_mul_left _ hm.le
    rw [cellSide,Nat.cast_add,Nat.cast_ofNat]
    linarith
  refine ⟨⟨q.toNat,by omega⟩,?_⟩
  simp only [expandCoord,Int.toNat_of_nonneg hq,he]

abbrev CellPoint (d T M : ℕ) := Fin (d+1) → Fin (cellSide T M)

structure CellFrame (d T M : ℕ) where
  start : ℕ
  r : Fin M
  h : Fin d → Fin M

namespace CellFrame
variable (F : CellFrame d T M) (n : CellPoint d T M)

def base := expandCoord F.start F.r (n 0).val
def step (i : Fin d) := expandCoord (-(T:ℤ)) (F.h i) (n i.succ).val
def site (A : Vertex d) := linearTerm A (F.base n) (F.step n)
def inside := ∀ A, F.start < F.site n A ∧ F.site n A ≤ F.start + (T:ℤ)

theorem inside_valid (hn : F.inside n) (A : Vertex d) :
    0 ≤ linearTerm A (F.base n - F.start - 1) (F.step n) ∧
    linearTerm A (F.base n - F.start - 1) (F.step n) < T := by
  have h := hn A
  unfold site linearTerm at h
  unfold linearTerm
  omega

def cube (hn : F.inside n) : Box d T := packBox _ _ (F.inside_valid n hn)

theorem cube_base (hn : F.inside n) :
    (origin 1 F.start (F.cube n hn):ℤ) = F.base n := by
  have h : 0 ≤ F.base n - F.start - 1 := by
    simpa [linearTerm] using (F.inside_valid n hn ∅).1
  change ((1*(F.start+(F.base n-F.start-1).toNat+1):ℕ):ℤ) = _
  omega

theorem cube_site (hn : F.inside n) (A : Vertex d) :
    ((F.start+(atV (F.cube n hn) A).val+1:ℕ):ℤ) = F.site n A := by
  have h := physical_vertex 1 F.start (F.cube n hn) A
  rw [F.cube_base n hn] at h
  simp only [Nat.cast_one,one_mul] at h
  exact h

end CellFrame
end
end Liouville.Interval
