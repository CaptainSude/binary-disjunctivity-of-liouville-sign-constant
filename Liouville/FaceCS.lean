import Liouville.FaceSplit
namespace Liouville.Interval
open Finset
noncomputable section
variable {k L : ℕ}

def lower (i : Fin k) := univ.filter (fun A : Vertex k => i ∉ A)
def left (i : Fin k) (F : Family k L) : Family k L := fun A => F (A.erase i)
def right (i : Fin k) (F : Family k L) : Family k L := fun A => F (insert i A)

def half (i : Fin k) (F : Family k L) (d : Flat i L) (x : Fin L) :=
  ∏ A ∈ lower i, pad (F A) (point x d.val A)

theorem half_left (i : Fin k) (F : Family k L) : half i (left i F) = half i F := by
  funext d x
  apply prod_congr rfl
  intro A ha
  rw [left,erase_eq_of_notMem (mem_filter.mp ha).2]

theorem join_low (i : Fin k) (p : Pair i L) {A : Vertex k} (ha : i ∉ A) :
    point p.2.1 (join i p) A = point p.2.1 p.1.val A := by
  unfold point
  congr 1
  apply sum_congr rfl
  intro j hj
  rw [join,Function.update_of_ne (show j ≠ i from by rintro rfl; contradiction)]

theorem join_high (i : Fin k) (p : Pair i L) {A : Vertex k} (ha : i ∉ A) :
    point p.2.1 (join i p) (insert i A) = point p.2.2 p.1.val A := by
  have h := join_low i p ha
  unfold point at *
  rw [sum_insert ha]
  have he : ((join i p) i).val = (p.2.2.val:ℤ)-p.2.1.val := by simp [join]
  omega

theorem split_term (F : Family k L) (i : Fin k) (p : Pair i L) :
    term F p.2.1 (join i p) = half i F p.1 p.2.1 * half i (right i F) p.1 p.2.2 := by
  unfold term
  rw [← prod_filter_mul_prod_filter_not univ (fun A : Vertex k => i ∉ A)]
  congr 1
  · apply prod_congr rfl
    intro A ha
    rw [join_low i p (mem_filter.mp ha).2]
  symm
  refine prod_bij' (fun A _ => insert i A) (fun B _ => B.erase i) ?_ ?_ ?_ ?_ ?_
  · simp
  · simp [lower]
  · intro A ha
    exact erase_insert (mem_filter.mp ha).2
  · intro B hb
    exact insert_erase (not_not.mp (mem_filter.mp hb).2)
  intro A ha
  rw [right,join_high i p (mem_filter.mp ha).2]

def faceSum (i : Fin k) (F : Family k L) (d : Flat i L) := ∑ x, half i F d x

theorem split_sum (i : Fin k) (F : Family k L) :
    mixed F = ∑ d, faceSum i F d * faceSum i (right i F) d := by
  rw [mixed_pairs F i,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro d _
  rw [Fintype.sum_prod_type,faceSum,faceSum,sum_mul]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  exact sum_congr rfl (fun y _ => split_term F i (d,x,y))

theorem double_left (i : Fin k) (F : Family k L) :
    mixed (left i F) = ∑ d, faceSum i F d ^ 2 := by
  have e : right i (left i F) = left i F := by
    funext A
    simp [left,right]
  rw [split_sum i,e]
  simp only [faceSum,half_left,sq]

theorem double_right (i : Fin k) (F : Family k L) :
    mixed (right i F) = ∑ d, faceSum i (right i F) d ^ 2 := by
  have e : right i (right i F) = right i F := by
    funext A
    simp [right]
  rw [split_sum i,e]
  simp only [sq]

theorem reflect (i : Fin k) (F : Family k L) :
    mixed F ^ 2 ≤ mixed (left i F) * mixed (right i F) := by
  rw [double_left,double_right,split_sum i]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

end
end Liouville.Interval
