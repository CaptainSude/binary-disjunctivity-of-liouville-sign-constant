import Liouville.MellinArc
namespace Liouville.Mellin
open Finset MeasureTheory AddCircle Spectrum Characters
noncomputable section
attribute [local instance] period32
variable {X H x p m q : ℕ} {u P : ℝ}

theorem expand_pos (hp : 0 < (X:ℝ)) {t c : ℝ} (ht : 0 < t) (hc : 0 < c) :
    pos X (t*c) = pos X t + Real.log c := by
  rw [pos,pos,mul_div_right_comm,Real.log_mul (by positivity) hc.ne']

theorem round_bounds (hu : u ∈ Set.Icc (0:ℝ) 1) :
    (x:ℝ)+width X H x u ≤ x*ratio X H u ∧
    x*ratio X H u < (x:ℝ)+width X H x u + 1 := by
  have ht : 0 ≤ (x:ℝ)*u*(H/X:ℝ) := by have := hu.1; positivity
  have hl := Nat.floor_le ht
  have hr := Nat.lt_floor_add_one ((x:ℝ)*u*(H/X:ℝ))
  unfold width ratio
  constructor <;> linarith

def sensed (X H : ℕ) (u : ℝ) (s : Torus) (n : ℕ) :=
  s - (pos X n : Torus) ∈ kernel X H u

theorem sandwich {s : ℝ} (hx : x ∈ Ico X (2*X)) (hh : H ≤ X)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hs : s ∈ cell X x) {n : ℕ}
    (hl : X ≤ 2*n) (hr : n ≤ 8*X) :
    (n ∈ Ioc x (x+width X H x u) → sensed X H u ↑s n) ∧
    (sensed X H u ↑s n → n ∈ Ioc x (x+width X H x u+1)) := by
  obtain ⟨hp,ha,hb⟩ := facts hx
  have hn : 0 < (n:ℝ) := by linarith [show (X:ℝ) ≤ 2*n by exact_mod_cast hl]
  have hc := ratio_bounds hh hu
  have h₀ := zero_lt_one.trans_le hc.1
  have ht := position_bound (t := n) hp (by exact_mod_cast hl) (by exact_mod_cast hr)
  have hw := round_bounds (x := x) (X := X) (H := H) hu
  unfold sensed kernel
  rw [in_kernel (cell_inside hx hs) ht hc]
  constructor
  · intro h
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp h
    constructor
    · apply le_trans _ (add_le_add hs.1 le_rfl)
      rw [← expand_pos hp (by positivity) h₀,pos_le hp hn (by positivity)]
      linarith [show (n:ℝ) ≤ x+width X H x u by exact_mod_cast h₂]
    apply hs.2.trans
    rw [pos_le hp (by positivity) hn]
    linarith [show (x:ℝ)+1 ≤ n by exact_mod_cast h₁]
  rintro ⟨h₁,h₂⟩
  have he := h₁.trans (add_le_add hs.2 le_rfl)
  rw [← expand_pos hp (by positivity) h₀,pos_le hp hn (by positivity)] at he
  have hf := (pos_le hp (by positivity) hn).mp (hs.1.trans h₂)
  rw [mem_Ioc]
  constructor
  · exact_mod_cast (show (x:ℝ) < n by linarith)
  apply Nat.le_of_lt_succ
  exact_mod_cast (show (n:ℝ) < x+width X H x u+1+1 by linarith [hc.2])

end
end Liouville.Mellin
