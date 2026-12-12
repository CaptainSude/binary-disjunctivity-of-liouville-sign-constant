import Liouville.TileConstruct
import Liouville.WaveCoordinates

namespace Liouville.Tile
open Tower Finset Filter Collision
noncomputable section
open scoped Classical

variable {I G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
  {M : Model P Γ} {A : M.Sequence I} {E : ℕ → Finset I}
  {b d : ℕ} {J : Fin b → Fin b → ℤ} {W : ℕ → ℝ}
  {a : Fin b → Coeff.Field ℝ} {z : Coeff.Field ℝ}

def angular_axis {T : Mesh} {v : Fin T.V} {x : ℕ} {K : ℝ} {w : Fin b → ℝ}
    (D : Axis T v x b d K w) :
    Axis T v x b d (2*Real.pi*K) (fun j => 2*Real.pi*w j) where
  a t j := 2*Real.pi*D.a t j
  d t j := 2*Real.pi*D.d t j
  diff j t := (D.diff j t).const_mul _
  horizontal j := by
    obtain ⟨q,hq,eq⟩ := D.horizontal j
    refine ⟨Polynomial.C (2*Real.pi)*q,(Polynomial.natDegree_C_mul_le _ _).trans hq,?_⟩
    intro t
    rw [Polynomial.eval_mul,Polynomial.eval_C,eq,mul_sub]
  small i hi j := by
    rw [← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)]
    exact mul_le_mul_of_nonneg_left (D.small i hi j) (by positivity)

namespace Run
variable (F : Run A E W d J a z)

/-- Angles are expressed in radians. The axis and its derivative are
scaled by the same factor as the reference velocity. -/
def angular : FlatFields F.mesh b d (2*Real.pi*F.K) where
  nonneg := mul_nonneg (by positivity) F.flat.nonneg
  w i v j := 2*Real.pi*F.flat.w i v j
  data i v x hx := angular_axis (F.flat.data i v x hx)

theorem angular_eval (i : ℕ) (v : Fin (F.mesh i).V) (x : ℕ) (hx : x ∈ (F.mesh i).S) :
    (F.angular.data i v x hx).a =
      fun t j => 2*Real.pi*(observe W a z (F.ψ i) (F.frame i).T x t).a j := rfl

theorem angular_speed : ∀ᶠ i in atTop, ∀ X : ℕ, (F.mesh i).Y ≤ X →
    ∀ v j, (F.mesh i).Y*|(F.angular.w i v) j| ≤ (X:ℝ)^(F.B+3) := by
  filter_upwards [F.height.eventually (eventually_ge_atTop F.K),
    F.height.eventually (eventually_ge_atTop (4*Real.pi))] with i hk hp X hX v j
  let y := (F.mesh i).Y
  have hy : 1 ≤ y := F.large.trans hk
  have hy' : 0 ≤ y := zero_le_one.trans hy
  have hb : |F.flat.w i v j| ≤ y^F.B + F.K := (F.frame i).velocity_bound F.large hy v j
  have h₁ : y^F.B ≤ y^(F.B+1) := pow_le_pow_right₀ hy (by omega)
  have h₂ : F.K ≤ y^(F.B+1) :=
    hk.trans (by simpa using pow_le_pow_right₀ hy (Nat.succ_pos F.B))
  change y*|2*Real.pi*F.flat.w i v j| ≤ _
  rw [abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)]
  calc
    _ ≤ y*(2*Real.pi*(2*y^(F.B+1))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (hb.trans (by linarith only [h₁,h₂])) (by positivity)) hy'
    _ = y*(4*Real.pi)*y^(F.B+1) := by ring
    _ ≤ y*y*y^(F.B+1) := by gcongr
    _ = y^(F.B+3) := by ring
    _ ≤ _ := pow_le_pow_left₀ hy' hX _
end Run

theorem physical_clock {x X H : ℕ} {Y W u L : ℝ} {m : ℕ}
    (hx : X ≤ x) (hy : 1 ≤ Y) (hh : 0 < H) (hh' : Y*H ≤ X)
    (_hp : 0 < L) (he : L*u = (x:ℝ)) (hw : W = (m:ℝ)*L) :
    ∃ c : ℝ, |Abelian.clock Y c x 0| ≤ 1 ∧ ∀ j : ℕ,
      clock W u Y (Abelian.clock Y c x j) = (m:ℝ)*((x+1+j:ℕ):ℝ) := by
  have hy' : 0 < Y := zero_lt_one.trans_le hy
  have hxy : Y ≤ (x:ℝ) := (le_mul_of_one_le_right hy'.le
    (by exact_mod_cast hh : 1 ≤ (H:ℝ))).trans (hh'.trans (Nat.cast_le.mpr hx))
  have hx' := hy'.trans_le hxy
  let c := -(Y*Real.log x)
  have hc (j : ℕ) : Abelian.clock Y c x j =
      Y*Real.log (((x+1+j:ℕ):ℝ)/x) := by
    rw [Real.log_div (by positivity) hx'.ne',mul_sub]
    rfl
  refine ⟨c,?_,?_⟩
  · rw [hc,Nat.add_zero,Nat.cast_add,Nat.cast_one]
    have hq : 1 ≤ ((x:ℝ)+1)/x := (one_le_div hx').mpr (by linarith)
    rw [abs_of_nonneg (mul_nonneg hy'.le (Real.log_nonneg hq))]
    apply le_trans (mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hq)) hy'.le)
    rw [show ((x:ℝ)+1)/x-1 = 1/(x:ℝ) by field_simp; ring,← mul_div_assoc,mul_one]
    exact (div_le_one hx').mpr hxy
  intro j
  rw [clock,hc,mul_div_cancel_left₀ _ hy'.ne',Real.exp_log (by positivity),
    hw,mul_assoc (m:ℝ),he,mul_assoc,mul_div_cancel₀ _ hx'.ne']

end
end Liouville.Tile
