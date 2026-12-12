import Liouville.ReturnBridge
namespace Liouville.Sliding
open Finset Filter Topology Fit
noncomputable section

structure Scales where
  X : ℕ → ℕ
  H : ℕ → ℕ
  large : Tendsto X atTop atTop
  long : Tendsto H atTop atTop
  short : Tendsto (fun n => Real.log (H n) / Real.log (X n)) atTop (𝓝 0)
  lower : Tendsto (fun n => Real.log (Real.log (X n)) / Real.log (H n)) atTop (𝓝 0)

structure Spaced (X H : ℕ) (S : Finset ℕ) : Prop where
  inside : S ⊆ Ico X (X+X)
  apart : ∀ x ∈ S, ∀ y ∈ S, x < y → x+100*H ≤ y

theorem Spaced.sub {X H : ℕ} {S T : Finset ℕ} (h : Spaced X H S) (ht : T ⊆ S) :
    Spaced X H T :=
  ⟨ht.trans h.inside,fun x hx y hy => h.apart x (ht hx) y (ht hy)⟩

theorem Spaced.residue {X H : ℕ} {S : Finset ℕ} (h : S ⊆ Ico X (X+X)) (r : ℕ) :
    Spaced X H (S.filter fun x => x % (100*H) = r) := by
  refine ⟨(filter_subset _ _).trans h,?_⟩
  intro x hx y hy hxy
  have he := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  have hx' := Nat.mod_add_div x (100*H)
  have hy' := Nat.mod_add_div y (100*H)
  have hl : x/(100*H) < y/(100*H) := by
    by_contra! hn
    have := Nat.mul_le_mul_left (100*H) hn
    omega
  have hu := Nat.mul_le_mul_left (100*H) hl
  rw [Nat.mul_succ] at hu
  omega

def localSum (H x : ℕ) (f : Row) :=
  ∑ i ∈ range H, sign (x+1+i)*f i

def Hit (F : Set Row) (H : ℕ) (η : ℝ) (x : ℕ) :=
  ∃ f ∈ F, η*H < |localSum H x f|

def Few (F : Set Row) :=
  ∀ A : Scales, ∀ η δ : ℝ, 0 < η → 0 < δ → ∀ᶠ n in atTop, ∀ S : Finset ℕ,
    Spaced (A.X n) (A.H n) S → (∀ x ∈ S, Hit F (A.H n) η x) →
      (S.card:ℝ)*A.H n ≤ δ*A.X n

theorem Few.count {F : Set Row} (h : Few F) (A : Scales) {η δ : ℝ}
    (he : 0 < η) (hd : 0 < δ) :
    ∀ᶠ n in atTop, ∀ S : Finset ℕ, S ⊆ Ico (A.X n) (A.X n + A.X n) →
      (∀ x ∈ S, Hit F (A.H n) η x) → (S.card:ℝ) ≤ δ*A.X n := by
  filter_upwards [h A η (δ/100) he (by positivity),A.long.eventually (eventually_gt_atTop 0)]
    with n hn hp
  intro S hs hh
  let M := 100*A.H n
  have hm : 0 < M := by unfold M; positivity
  have hd' := sum_le_sum (s := range M) fun r _ =>
    hn _ (Spaced.residue hs r) (fun x hx => hh x (mem_filter.mp hx).1)
  have heq := card_eq_sum_card_fiberwise (s := S) (t := range M) (f := fun x => x%M)
    (fun x _ => mem_range.mpr (Nat.mod_lt _ hm))
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hp : 0 < (A.H n:ℝ))
  rw [heq,Nat.cast_sum]
  rw [← sum_mul,sum_const,card_range,nsmul_eq_mul] at hd'
  apply hd'.trans
  unfold M
  push_cast
  exact le_of_eq (by ring)

end
end Liouville.Sliding
