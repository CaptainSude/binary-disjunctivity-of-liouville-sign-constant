import Liouville.ClusterPackStart
namespace Liouville.ClusterPack
open Finset
open scoped Classical
noncomputable section
variable {α : Type} {V : Finset α} {k u N l t : ℕ}
  {R S T W : α → α → Prop} {C P : Finset (Finset α)}

abbrev Point := ℝ × ℕ

def location (p : ℝ) (x : Point) := x.2*x.1/p

variable {Y : ℕ} {p : ℝ} {A : Finset ℝ} {L : Finset ℕ}

structure Window (A : Finset ℝ) (L : Finset ℕ) (p : ℝ) (Y : ℕ) : Prop where
  positive : 0 < p
  band : ∀ q ∈ L, p ≤ q ∧ (q:ℝ) ≤ 2*p
  range : ∀ x ∈ A, 0 ≤ x ∧ x ≤ 2*Y
  separated : ∀ x ∈ A, ∀ y ∈ A, |x-y| < 1 → x = y

theorem Window.bounds (h : Window A L p Y) {x : Point} (hx : x ∈ A ×ˢ L) :
    0 ≤ location p x ∧ location p x ≤ 4*Y := by
  obtain ⟨ha,hb⟩ := mem_product.mp hx
  obtain ⟨hl,hu⟩ := h.range x.1 ha
  have hp := h.positive
  unfold location
  refine ⟨by positivity,(div_le_iff₀ hp).mpr ?_⟩
  linarith only [mul_le_mul (h.band _ hb).2 hu hl (by positivity)]

theorem Window.unique (h : Window A L p Y) {x y : Point} (hx : x ∈ A ×ˢ L)
    (hy : y ∈ A ×ˢ L) (he : x.2 = y.2) (ht : |location p x - location p y| < 1) : x = y := by
  obtain ⟨ha,hb⟩ := mem_product.mp hx
  have hp := h.positive
  have hg := (h.band _ hb).1
  apply Prod.ext _ he
  apply h.separated _ ha _ (mem_product.mp hy).1
  rw [location,location,← he,← sub_div,← mul_sub,abs_div,abs_mul,abs_of_pos hp,
    abs_of_nonneg (Nat.cast_nonneg _),div_lt_iff₀ hp,one_mul] at ht
  apply lt_of_mul_lt_mul_left _ (hp.le.trans hg)
  linarith

theorem Window.spread {D : ℕ} (h : Window A L p Y) {s : ℝ} {B : Finset Point}
    (hs : B ⊆ A ×ˢ L) (hw : ∀ x ∈ B, |location p x-s| ≤ D) :
    B.card ≤ L.card * (2*D+1) := by
  let f := fun x => location p x - s + D
  have hh (x) (hx : x ∈ B) : 0 ≤ f x ∧ f x ≤ 2*D := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hw x hx)
    unfold f
    constructor <;> linarith
  rw [← card_range (2*D+1),← card_product]
  apply card_le_card_of_injOn (fun x => (x.2,⌊f x⌋₊))
  · intro x hx
    apply mem_product.mpr
    refine ⟨(mem_product.mp (hs hx)).2,mem_range.mpr ?_⟩
    rw [Nat.floor_lt (hh x hx).1]
    push_cast
    linarith [(hh x hx).2]
  intro x hx y hy he
  obtain ⟨ha,hb⟩ := Prod.mk.inj he
  apply h.unique (hs hx) (hs hy) ha
  have h₁ := Nat.floor_le (hh x hx).1
  have h₂ := Nat.floor_le (hh y hy).1
  have h₃ := Nat.lt_floor_add_one (f x)
  have h₄ := Nat.lt_floor_add_one (f y)
  rw [hb] at h₁ h₃
  rw [show location p x - location p y = f x-f y by unfold f; ring]
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

theorem Window.ball_size {R : Point → Point → Prop} {D : ℕ} (h : Window A L p Y)
    (hd : ∀ x ∈ A ×ˢ L, ∀ y ∈ A ×ˢ L, R x y → |location p x - location p y| ≤ D)
    (x : Point) (hx : x ∈ A ×ˢ L) :
    (ball (A ×ˢ L) R x).card ≤ L.card * (2*(2*D)+1) := by
  apply h.spread (s:=location p x) (filter_subset _ _)
  intro y hy
  obtain ⟨hy,z,hz,h₁,h₂⟩ := mem_filter.mp hy
  rw [abs_sub_comm]
  push_cast
  exact (abs_sub_le _ (location p z) _).trans
    ((add_le_add (hd _ hx _ hz h₁) (hd _ hz _ hy h₂)).trans_eq (by ring))

end
end Liouville.ClusterPack
