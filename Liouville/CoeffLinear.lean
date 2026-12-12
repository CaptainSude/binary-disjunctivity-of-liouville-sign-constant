import Liouville.CoeffRatio
import Liouville.CoeffRoots
import Liouville.CoeffDivisor
namespace Liouville.Coeff
open Finset Tower Filter Topology
noncomputable section
open scoped Classical
variable {V : Finset ℝ} {Q : Finset ℕ} {Y Z d e j n : ℕ} {p K ε : ℝ}

def numerator (r : ℚ) (e : ℕ) : (ZMod e)ˣ :=
  if h : IsUnit (r.num : ZMod e) then h.unit else 1

theorem numerator_val {r : ℚ} (h : e ∣ r.den) : (numerator r e : ZMod e) = r.num := by
  have hu := (ZMod.isUnit_iff_coprime _ _).mpr (Nat.Coprime.of_dvd_right h r.reduced)
  have hh : IsUnit (r.num : ZMod e) := by
    generalize r.num = z at *
    cases z with
    | ofNat m => simpa using hu
    | negSucc m => simpa using hu.neg
  rw [numerator,dif_pos hh,hh.unit_spec]

def linear (V : Finset ℝ) (Q : Finset ℕ) (p : ℝ) (e : ℕ) (a b : ℝ → (ZMod e)ˣ) :=
  (tuples V V Q p).filter (fun t =>
    t.2.1.Coprime e ∧ t.2.2.Coprime e ∧
    (t.2.2:ZMod e)*↑(a t.1.1) = (t.2.1:ZMod e)*↑(b t.1.2))

def powered (V : Finset ℝ) (Q : Finset ℕ) (p : ℝ) (e j : ℕ) (b : ℝ → (ZMod e)ˣ) :=
  (tuples V V Q p).filter (fun t =>
    t.2.1.Coprime e ∧ t.2.2.Coprime e ∧
    (t.2.2:ZMod e)^j*↑(b t.1.1) = (t.2.1:ZMod e)^j*↑(b t.1.2))

def Mixing (S : Finset ℝ) (Q : Finset ℕ) (p : ℝ) (Y Z : ℕ) (K ε : ℝ) :=
  ∀ V ⊆ S, ∀ e : ℕ, 0 < e → e ≤ Z → ∀ a b : ℝ → (ZMod e)ˣ,
    ((linear V Q p e a b).card:ℝ) ≤
      K*V.card^2*(Q.card:ℝ)^2/Y/(e.totient:ℝ) + ε*V.card*(Q.card:ℝ)^2

variable {S : Finset ℝ}

theorem Mixing.powered_bound (h : Mixing S Q p Y Z K ε) (hv : V ⊆ S)
    (he : 0 < e) (hz : e ≤ Z) [NeZero e] (j : ℕ) (b : ℝ → (ZMod e)ˣ) :
    ((powered V Q p e j b).card:ℝ) ≤ (roots e j).card *
      (K*V.card^2*(Q.card:ℝ)^2/Y/(e.totient:ℝ) + ε*V.card*(Q.card:ℝ)^2) := by
  obtain ⟨a,ha⟩ := ratio_mod j b
  let F (z : (ZMod e)ˣ) := linear V Q p e a (fun y => z*a y)
  have hs : powered V Q p e j b ⊆ (roots e j).biUnion F := by
    intro t ht
    obtain ⟨ht,hp,hq,hh⟩ := mem_filter.mp ht
    obtain ⟨z,hz,hz'⟩ := ha _ _ t.2.1 t.2.2 hp hq hh
    exact mem_biUnion.mpr ⟨z,mem_roots.mpr hz,mem_filter.mpr
      ⟨ht,hp,hq,by simpa only [Units.val_mul] using hz'⟩⟩
  have hh := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hs).trans card_biUnion_le)
  rw [Nat.cast_sum] at hh
  apply hh.trans
  rw [← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun z _ => h V hv e he hz _ _
end
end Liouville.Coeff
