import Liouville.CubeBridge
namespace Liouville.Interval
open Finset
noncomputable section
abbrev Step (L : ℕ) := Set.Icc (-(L:ℤ)) (L:ℤ)
abbrev Dir (k L : ℕ) := Fin k → Step L
abbrev Vertex (k : ℕ) := Finset (Fin k)
variable {k L : ℕ}

def point (x : Fin L) (d : Dir k L) (A : Vertex k) : ℤ :=
  x.val + ∑ i ∈ A, (d i).val

def Valid (x : Fin L) (d : Dir k L) :=
  ∀ A, 0 ≤ point x d A ∧ point x d A < L

abbrev Box (k L : ℕ) := {p : Fin L × Dir k L // Valid p.1 p.2}

instance : Fintype (Box k L) := by classical unfold Box; infer_instance

def atV (b : Box k L) (A : Vertex k) : Fin L :=
  ⟨(point b.val.1 b.val.2 A).toNat,by have := b.property A; omega⟩

theorem atV_cast (b : Box k L) (A : Vertex k) :
    ((atV b A).val:ℤ) = point b.val.1 b.val.2 A :=
  Int.toNat_of_nonneg (b.property A).1

theorem recover (A : Vertex k) : Function.Injective
    (fun b : Box k L => (atV b A,b.val.2)) := by
  rintro ⟨⟨x,d⟩,hx⟩ ⟨⟨y,e⟩,hy⟩ h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  change d = e at h₂
  subst e
  have he := congrArg (fun t : Fin L => (t.val:ℤ)) h₁
  dsimp only at he
  rw [atV_cast,atV_cast] at he
  simp only [point,add_left_inj,Int.natCast_inj] at he
  have : x = y := Fin.ext he
  subst y
  rfl

def side (k L : ℕ) := (L-1)/(k+1)+1

theorem side_scale (k L : ℕ) : L ≤ (k+1)*side k L := by
  have := Nat.lt_mul_div_succ (L-1) (Nat.succ_pos k)
  unfold side
  exact Nat.le_of_pred_lt (by simpa only [Nat.pred_eq_sub_one] using this)

theorem small_valid (hL : 0 < L) (x : Fin (side k L)) (d : Fin k → Fin (side k L))
    (A : Vertex k) : x.val + ∑ i ∈ A, (d i).val < L := by
  let r := (L-1)/(k+1)
  have hs : ∑ i ∈ A, (d i).val ≤ k*r := by
    have hc : A.card ≤ k := by simpa using card_le_univ A
    apply le_trans (sum_le_sum (s := A) (g := fun _ => r) (fun i _ =>
      Nat.le_of_lt_succ (d i).isLt))
    simpa using Nat.mul_le_mul_right r hc
  have ht : (k+1)*r ≤ L-1 := Nat.mul_div_le _ _
  rw [Nat.succ_mul] at ht
  have : x.val ≤ r := Nat.le_of_lt_succ x.isLt
  omega

def small (hL : 0 < L) (p : Fin (side k L) × (Fin k → Fin (side k L))) : Box k L :=
  let x : Fin L := ⟨p.1.val,by simpa using small_valid hL p.1 p.2 ∅⟩
  let d : Dir k L := fun i => ⟨(p.2 i).val,by
    have ht := small_valid hL p.1 p.2 {i}
    simp at ht
    constructor <;> omega⟩
  ⟨(x,d),by
    intro A
    change 0 ≤ (p.1.val:ℤ) + ∑ i ∈ A, ((p.2 i).val:ℤ) ∧
      (p.1.val:ℤ) + ∑ i ∈ A, ((p.2 i).val:ℤ) < L
    exact ⟨by exact add_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity),by exact_mod_cast small_valid hL p.1 p.2 A⟩⟩

theorem count_lower (k : ℕ) (hL : 0 < L) :
    side k L ^ (k+1) ≤ Fintype.card (Box k L) := by
  have inj : Function.Injective (small (k := k) hL) := by
    intro p q e
    refine Prod.ext (Fin.ext (congrArg (fun b => b.val.1.val) e)) ?_
    funext i
    apply Fin.ext
    exact Int.ofNat_injective (congrArg (fun b => (b.val.2 i).val) e)
  simpa [Fintype.card_fun,pow_succ'] using Fintype.card_le_of_injective _ inj

end
end Liouville.Interval
