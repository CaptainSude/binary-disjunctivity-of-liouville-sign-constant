import Liouville.Bridge
namespace Liouville.Residues.Cyclic
open Finset
noncomputable section

structure BitBook (B : ℕ) where
  size : ℕ
  pos : 0 < size
  read : Fin size → Fin B → Bool

variable {B d T : ℕ}

def bitAt (s : Tests) (i : Fin d) := s.getD i.val (fun _ => false)

def bits (d : ℕ) (s : Tests) (a : ℕ) := fun i : Fin d => bitAt s i a

theorem bits_key {s : Tests} (h : s.length ≤ d) {a b : ℕ} (e : bits d s a = bits d s b) :
    key s a = key s b := by
  apply List.ext_getElem (by simp [key])
  intro i hi _
  have hl : i < s.length := by simpa [key] using hi
  have hh := congrFun e (⟨i,hl.trans_le h⟩ : Fin d)
  simp only [bits,bitAt,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hl,Option.getD_some] at hh
  simp only [key,List.getElem_map]
  exact hh

theorem table_exists {s : Tests} (h : s.length ≤ d) {f : Tape}
    (hf : ∀ a b, key s a = key s b → f a = f b) :
    ∃ tab : (Fin d → Bool) → Label, ∀ a, tab (bits d s a) = f a := by
  classical
  refine ⟨fun z => if h : ∃ a, bits d s a = z then f h.choose else 0,?_⟩
  intro a
  have hx : ∃ b, bits d s b = bits d s a := ⟨a,rfl⟩
  dsimp only
  rw [dif_pos hx]
  exact hf _ _ (bits_key h hx.choose_spec)

namespace BitBook
variable (D : BitBook B)

abbrev Code (d : ℕ) := ((Fin d → Bool) → Label) × (Fin d → Fin D.size)
def decode (z : D.Code d) : Block B := fun i => z.1 (fun t => D.read (z.2 t) i)

theorem size_log (d : ℕ) :
    Real.log (Fintype.card (D.Code d)) = ((2^d:ℕ):ℝ)*Real.log 3 + d*Real.log D.size := by
  have hp := D.pos
  simp only [Code,Label,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_bool,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  push_cast
  rfl

def bitMiss (u v : Bool) : ℝ := if u = v then 0 else 1

theorem decode_error (z : D.Code d) (f : Fin B → Fin d → Bool) :
    mistakes (D.decode z) (fun i => z.1 (f i)) ≤
      ∑ t, ∑ i, bitMiss (D.read (z.2 t) i) (f i t) := by
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  by_cases h : (fun t => D.read (z.2 t) i) = f i
  · simp only [decode,h,if_true]
    exact sum_nonneg fun _ _ => by unfold bitMiss; split <;> norm_num
  have e : ∃ t, D.read (z.2 t) i ≠ f i t := by
    by_contra! bad
    exact h (funext bad)
  obtain ⟨t,ht⟩ := e
  have hb := single_le_sum (f := fun u => bitMiss (D.read (z.2 u) i) (f i u))
    (fun _ _ => by dsimp only [bitMiss]; split <;> norm_num) (mem_univ t)
  refine le_trans ?_ hb
  dsimp only
  rw [bitMiss,if_neg ht]
  split <;> norm_num

end BitBook
end
end Liouville.Residues.Cyclic
