import Liouville.Latest
namespace Liouville.Residues
open Filter Topology Finset
noncomputable section

def uniformAvg {T : Type} [Fintype T] (f : T → ℝ) := (∑ t, f t) / Fintype.card T

namespace uniformAvg
variable {T : Type} [Fintype T]

theorem mono {f g : T → ℝ} (h : ∀ i, f i ≤ g i) : uniformAvg f ≤ uniformAvg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)

theorem abs_bound (f : T → ℝ) : |uniformAvg f| ≤ uniformAvg (fun t => |f t|) := by
  unfold uniformAvg
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card T))]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)

theorem add (f g : T → ℝ) :
    uniformAvg (fun i => f i + g i) = uniformAvg f + uniformAvg g := by
  rw [uniformAvg,sum_add_distrib,add_div]
  rfl

theorem const [Nonempty T] (c : ℝ) : uniformAvg (fun _ : T => c) = c := by
  have hp : 0 < (Fintype.card T : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [uniformAvg,sum_const,card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ hp.ne']

theorem swap {U : Type} [Fintype U] (f : T → U → ℝ) :
    uniformAvg (fun i => ∑ j, f i j) = ∑ j, uniformAvg (fun i => f i j) := by
  unfold uniformAvg
  rw [sum_comm,sum_div]

theorem coordinate {I : Type} [Fintype I] [DecidableEq I] [Nonempty T] (i : I) (f : T → ℝ) :
    uniformAvg (fun w : I → T => f (w i)) = uniformAvg f := by
  classical
  let E := Equiv.piSplitAt i (fun _ => T)
  let U := {j : I // j ≠ i} → T
  have hp : 0 < (Fintype.card U : ℝ) := by exact_mod_cast Fintype.card_pos
  have h : ∑ w : I → T, f (w i) = ∑ z : T × U, f z.1 :=
    Fintype.sum_equiv E _ _ (fun _ => rfl)
  unfold uniformAvg
  rw [h,Fintype.card_congr E,Fintype.card_prod,Fintype.sum_prod_type]
  simp only [sum_const,card_univ,nsmul_eq_mul,← mul_sum,Nat.cast_mul]
  rw [mul_comm (Fintype.card T : ℝ),mul_div_mul_left _ _ hp.ne']

end uniformAvg

abbrev Draw (I : Type) (N : ℕ) := I → Fin N × Fin N

def tie {N : ℕ} (z : Fin N × Fin N) : ℝ := if z.1 = z.2 then 1 else 0

theorem tie_avg {N : ℕ} (_hN : 0 < N) : uniformAvg (@tie N) = 1/N := by
  unfold uniformAvg
  rw [Fintype.sum_prod_type]
  simp [tie]

variable {I : Type} [Fintype I] {N : ℕ}

def collisions (w : Draw I N) := ∑ i, tie (w i)

theorem collision_avg (I : Type) [Fintype I] [DecidableEq I] (hN : 0 < N) :
    uniformAvg (collisions (I := I) (N := N)) = (Fintype.card I:ℝ)/N := by
  letI : NeZero N := ⟨hN.ne'⟩
  unfold collisions
  rw [uniformAvg.swap (fun (w : Draw I N) i => tie (w i))]
  simp_rw [uniformAvg.coordinate _ tie,tie_avg hN]
  simp [div_eq_mul_inv]

def corner (w : Draw I N) (v : I → Bool) (i : I) : ℕ :=
  if v i then (w i).1.val else (w i).2.val

def latest (w : Draw I N) (i : I) : Bool := decide ((w i).2 < (w i).1)

def cubeOffset (K : ℕ) (w : Draw I N) (v : I → Bool) := K * ∑ i, corner w v i

theorem separated (w : Draw I N) (h : ∀ i, (w i).1 ≠ (w i).2)
    {g K : ℕ} (hk : g < K) (v : I → Bool) (hv : v ≠ latest w) :
    cubeOffset K w v + g < cubeOffset K w (latest w) := by
  have hlt : ∑ i, corner w v i < ∑ i, corner w (latest w) i := by
    apply sum_lt_sum
    · intro i _
      simp only [corner,latest,decide_eq_true_eq]
      split_ifs <;> omega
    · obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
      refine ⟨i,mem_univ _,?_⟩
      have hn := h i
      unfold corner latest at *
      cases hh : v i <;> simp [hh] at hi ⊢ <;> split_ifs <;> omega
  unfold cubeOffset
  have hm := Nat.mul_le_mul_left K (Nat.succ_le_of_lt hlt)
  rw [Nat.mul_succ] at hm
  omega

theorem collision_nn (w : Draw I N) : 0 ≤ collisions w :=
  sum_nonneg fun _ _ => by unfold tie; split <;> norm_num

theorem collision_one (w : Draw I N) {i : I} (h : (w i).1 = (w i).2) :
    1 ≤ collisions w := by
  have hh := single_le_sum (s := univ) (f := fun j => tie (w j))
    (fun j _ => by dsimp only [tie]; split <;> norm_num) (mem_univ i)
  dsimp only at hh
  rwa [show tie (w i) = 1 from if_pos h] at hh

namespace RemoteBias
variable {X : ℕ → ℕ} {S : StableWindows X} (B : RemoteBias S)
variable [DecidableEq I]

def cubeMean (K : ℕ) (w : Draw I N) (n : ℕ) :=
  meanOn (X n) (fun j => ∏ v : I → Bool, B.R n (j+cubeOffset K w v))

theorem cube_unit (K : ℕ) (w : Draw I N) {n : ℕ} (hn : 0 < mass (X n) ((X n)^2)) :
    |B.cubeMean K w n| ≤ 1 := by
  refine (mean_abs hn _).trans ?_
  exact (mean_mono hn (g := fun _ => 1) (fun j _ =>
    B.prod_bound (cubeOffset K w) univ n j)).trans_eq (mean_const hn _)

/-- Sample all translation parameters on a fixed lattice Kℕ. Once K
exceeds the residual gap, only exact coordinate ties can be bad. -/
theorem cube_small (I : Type) [Fintype I] [DecidableEq I] {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, ∀ N : ℕ, 0 < N →
      ∀ᶠ n in atTop, uniformAvg (fun w : Draw I N => |B.cubeMean K w n|) ≤
        ε + (Fintype.card I:ℝ)/N := by
  obtain ⟨g,hg⟩ := (B.isolated_vertex (I := I → Bool) he).exists
  filter_upwards [eventually_gt_atTop g] with K hK
  intro N hN
  letI : NeZero N := ⟨hN.ne'⟩
  have hs (w : Draw I N) : ∀ᶠ n in atTop, |B.cubeMean K w n| ≤ ε + collisions w := by
    by_cases h : ∀ i, (w i).1 ≠ (w i).2
    · filter_upwards [hg _ _ (separated w h hK)] with n hn
      exact hn.le.trans (le_add_of_nonneg_right (collision_nn w))
    push_neg at h
    obtain ⟨i,hi⟩ := h
    filter_upwards [S.positive] with n hn
    exact (B.cube_unit K w hn).trans ((collision_one w hi).trans (le_add_of_nonneg_left he.le))
  filter_upwards [eventually_all.mpr hs] with n hn
  refine (uniformAvg.mono hn).trans_eq ?_
  rw [uniformAvg.add (fun _ => ε) collisions,uniformAvg.const,collision_avg I hN]

end RemoteBias
end
end Liouville.Residues
