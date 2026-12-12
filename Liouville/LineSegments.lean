import Liouville.LineTrace
namespace Liouville.Interval
open Fit Finset Residues
noncomputable section
variable {x W r H : ℕ} {D : Catalog} {c e u : ℕ} {f g : Row}

theorem restricted_orbit {O : OrbitClass} (j : Index x W) (hr : 0 < r)
    (hf : O.onTiles W f) :
    ∃ F ∈ O.family, ∀ n < size j r, f (r*(offset j r+n+1)) = F n := by
  obtain ⟨F,hF,he⟩ := hf j.val
  let b := r*(offset j r+1)-j.val*W
  have h0 := Nat.lt_mul_div_succ (j.val*W-1) hr
  have hj := j.property.2.1
  have hbase : j.val*W + b = r*(offset j r+1) := by unfold b offset; omega
  refine ⟨_,O.progression _ hF b r hr,?_⟩
  intro n hn
  have hl : offset j r+n+1 ≤ (j.val*W-1+W)/r := by unfold size at hn; omega
  have hu := (Nat.le_div_iff_mul_le hr).mp hl
  rw [mul_comm] at hu
  have h : j.val*W+(b+r*n) = r*(offset j r+n+1) := by rw [← add_assoc,hbase]; ring
  rw [← h,he _ (by omega)]

def chunkRow (j : Index x W) (r s H : ℕ) (f g : Row) (n : ℕ) :=
  if n < H ∧ s+n < size j r then lineRow j r f g (s+n) else 0

theorem chunk_segment (j : Index x W) (hr : 0 < r) (hh : 0 < H)
    (hm : ∀ F ∈ (D.O c).family, ∀ G ∈ (D.O e).family, F*G ∈ (D.O u).family)
    (hf : (D.O c).onTiles W f) (hg : (D.O e).onTiles H g) (s : ℕ) :
    segments (D.O u) 1 (chunkRow j r s H f g) := by
  obtain ⟨F,hF,he⟩ := restricted_orbit j hr hf
  obtain ⟨q,G,hG,K,hK,hg'⟩ := one_cut hg hh (le_refl H) (offset j r+s+1)
  refine Or.inr ⟨0,q,min H (size j r-s),Nat.zero_le _,_,
    hm _ ((D.O c).progression F hF s 1 one_pos) _ hG,_,
    hm _ ((D.O c).progression F hF (s+q) 1 one_pos) _ hK,1,abs_one.le,fun n => ?_⟩
  unfold chunkRow
  by_cases hn : n < H ∧ s+n < size j r
  · rw [if_pos hn,if_pos (by omega),one_mul,lineRow,he _ hn.2,
      show offset j r+(s+n)+1 = offset j r+s+1+n by omega,hg' n hn.1]
    split
    · simp
    next ht =>
      simp only [Pi.mul_apply,one_mul]
      rw [show s+q+(n-q)=s+n by omega]
  rw [if_neg hn,if_neg (by omega)]

end
end Liouville.Interval
