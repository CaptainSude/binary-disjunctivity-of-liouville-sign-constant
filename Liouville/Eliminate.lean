import Liouville.VanDerCorput
namespace Liouville.Residues
open Finset Filter Topology
noncomputable section

/-- Joint sampling space with harmonic first marginal. -/
structure Origin (X : ℕ → ℕ) (Z : Type) where
  M : ℕ → ProbMean Z
  pos : Z → ℕ
  marginal : ∀ᶠ n in atTop, ∀ f : ℕ → ℝ, (M n).E (f ∘ pos) = meanOn (X n) f

variable {X : ℕ → ℕ} {Z I : Type} {K d : ℕ}

/-- Each direction fixes one input. All translate the residual by the
same positive multiple K of the translation parameter. -/
structure Directions (O : Origin X Z) (K d : ℕ) where
  move : Fin d → ℕ → Z → Z
  inc : ∀ i a z, O.pos (move i a z) = O.pos z + K*a
  commute : ∀ i j a b z, move i a (move j b z) = move j b (move i a z)
  invariant : ∀ i a, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    ∀ f : Z → ℝ, (∀ z, |f z| ≤ 1) →
    |(O.M n).E (f ∘ move i a) - (O.M n).E f| < ε

variable {O : Origin X Z}

structure Inputs (D : Directions O K d) where
  F : Fin d → ℕ → Z → ℝ
  unit : ∀ i n z, |F i n z| ≤ 1
  fixed : ∀ i a n z, F i n (D.move i a z) = F i n z

def Directions.tail (D : Directions O K (d+1)) : Directions O K d where
  move i := D.move i.succ
  inc i := D.inc i.succ
  commute i j := D.commute i.succ j.succ
  invariant i := D.invariant i.succ

namespace Inputs
variable {D : Directions O K (d+1)} (U : Inputs D)

def pair (a b : ℕ) : Inputs D.tail where
  F i n z := U.F i.succ n (D.move 0 a z) * U.F i.succ n (D.move 0 b z)
  unit _ _ _ := small_mul (U.unit _ _ _) (U.unit _ _ _)
  fixed i c n z := by
    dsimp only [Directions.tail]
    rw [D.commute 0 i.succ a c,D.commute 0 i.succ b c,U.fixed,U.fixed]

end Inputs

def branch (a b : ℕ) (v : Bool) := if v then a else b
def extendTimes (t : I → ℕ) (a b : ℕ) (w : I × Bool) := t w.1 + branch a b w.2

def Peak (t : I → ℕ) := ∃ i, ∀ j, j ≠ i → t j < t i

theorem Peak.extend {t : I → ℕ} (h : Peak t) {a b : ℕ} (hab : a ≠ b) :
    Peak (extendTimes t a b) := by
  obtain ⟨i,hi⟩ := h
  refine ⟨(i,decide (b < a)),?_⟩
  rintro ⟨j,v⟩ hj
  by_cases e : j = i
  · subst j
    cases v <;> simp [extendTimes,branch] at hj ⊢ <;> split_ifs <;> omega
  · have ht := hi j e
    cases v <;> simp [extendTimes,branch] <;> split_ifs <;> omega

namespace RemoteBias
variable {S : StableWindows X} (B : RemoteBias S)
variable [Fintype I]

def block (t : I → ℕ) (K n j : ℕ) := ∏ i, B.R n (j+K*t i)

theorem block_bound (t : I → ℕ) (K n j : ℕ) : |B.block t K n j| ≤ 1 :=
  B.prod_bound (fun i => K*t i) univ n j

theorem split_block (t : I → ℕ) (K n j a b : ℕ) :
    B.block (extendTimes t a b) K n j = B.block t K n (j+K*a) * B.block t K n (j+K*b) := by
  unfold block
  rw [Fintype.prod_prod_type,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  rw [Fintype.prod_bool]
  simp only [extendTimes,branch,if_true,Bool.false_eq_true,if_false]
  ring_nf

def integrand {D : Directions O K d} (t : I → ℕ) (U : Inputs D) (n : ℕ) (z : Z) :=
  B.block t K n (O.pos z) * ∏ i, U.F i n z

theorem bounded {D : Directions O K d} (t : I → ℕ) (U : Inputs D) (n : ℕ) (z : Z) :
    |B.integrand t U n z| ≤ 1 := by
  apply small_mul (B.block_bound _ _ _ _)
  rw [Finset.abs_prod]
  exact prod_le_one (fun i _ => abs_nonneg _) (fun i _ => U.unit i n z)

section
variable {D : Directions O K (d+1)} (t : I → ℕ) (U : Inputs D)

def rest (n a : ℕ) (z : Z) := B.block t K n (O.pos z + K*a) *
  ∏ i : Fin d, U.F i.succ n (D.move 0 a z)

theorem rest_bound (n a : ℕ) (z : Z) : |B.rest t U n a z| ≤ 1 := by
  apply small_mul (B.block_bound _ _ _ _)
  rw [Finset.abs_prod]
  exact prod_le_one (fun i _ => abs_nonneg _) (fun i _ => U.unit _ _ _)

theorem rest_eq (n a : ℕ) : (fun z => U.F 0 n z * B.rest t U n a z) =
    B.integrand t U n ∘ D.move 0 a := by
  funext z
  dsimp only [integrand,Function.comp_apply,rest]
  rw [Fin.prod_univ_succ,U.fixed,D.inc]
  ring

theorem rest_pair (n a b : ℕ) : (fun z => B.rest t U n a z * B.rest t U n b z) =
    B.integrand (extendTimes t a b) (U.pair a b) n := by
  funext z
  dsimp only [rest,integrand,Inputs.pair]
  rw [B.split_block,prod_mul_distrib]
  ring

theorem reduce {ε : ℝ} (he : 0 < ε)
    (h : ∀ a b : ℕ, a ≠ b → ∀ᶠ n in atTop,
      |(O.M n).E (B.integrand (extendTimes t a b) (U.pair a b) n)| < ε^2/8) :
    ∀ᶠ n in atTop, |(O.M n).E (B.integrand t U n)| < ε := by
  obtain ⟨N,hN⟩ := exists_nat_gt (8/ε^2)
  have hs (i : Fin N) := D.invariant 0 i.val (ε/2) (by positivity)
  have hp (i j : Fin N) : ∀ᶠ n in atTop, i ≠ j →
      |(O.M n).E (B.integrand (extendTimes t i.val j.val) (U.pair i.val j.val) n)| < ε^2/8 := by
    by_cases e : i = j
    · exact Eventually.of_forall fun _ hne => (hne e).elim
    exact (h _ _ (fun eq => e (Fin.ext eq))).mono fun _ hn _ => hn
  filter_upwards [eventually_all.mpr hs,
    eventually_all.mpr (fun i => eventually_all.mpr (hp i))] with n hn hm
  apply (O.M n).discard he hN (U.F 0 n) (fun i => B.rest t U n i.val)
    (U.unit _ _) (fun _ => B.rest_bound _ _ _ _)
  · intro i
    rw [B.rest_eq]
    exact hn i _ (B.bounded t U n)
  · intro i j hij
    rw [B.rest_pair]
    exact hm _ _ hij

end
/-- Repeated Cauchy--Schwarz with a distinct pair selected at each step.
The lattice spacing is chosen before the shifts and bounded inputs. -/
theorem eliminate (d : ℕ) {ε : ℝ} (he : 0 < ε) (I : Type) [Fintype I] :
    ∀ᶠ K : ℕ in atTop, ∀ (O : Origin X Z) (D : Directions O K d)
      (t : I → ℕ), Peak t → ∀ U : Inputs D,
        ∀ᶠ n in atTop, |(O.M n).E (B.integrand t U n)| < ε := by
  classical
  induction d generalizing ε I with
  | zero =>
    obtain ⟨g,hg⟩ := (B.isolated_vertex (I := I) he).exists
    filter_upwards [eventually_gt_atTop g] with K hK
    intro O D t ht U
    obtain ⟨v,hv⟩ := ht
    have hs (i) (hi : i ≠ v) : K*t i + g < K*t v := by
      have hh := Nat.mul_le_mul_left K (Nat.succ_le_of_lt (hv i hi))
      rw [Nat.mul_succ] at hh
      omega
    filter_upwards [hg (fun i => K*t i) v hs,O.marginal] with n hn hm
    have eq : B.integrand t U n = B.block t K n ∘ O.pos := by
      funext z
      simp [integrand]
    rw [eq,hm]
    exact hn
  | succ d ih =>
    have hp : 0 < ε^2/8 := by positivity
    filter_upwards [ih hp (I × Bool)] with K hK
    intro O D t ht U
    apply B.reduce t U he
    exact fun a b hab => hK O D.tail _ (ht.extend hab) (U.pair a b)

theorem directions_small (d : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, ∀ (O : Origin X Z) (D : Directions O K d) (U : Inputs D),
      ∀ᶠ n in atTop, |(O.M n).E (fun z => B.R n (O.pos z) * ∏ i, U.F i n z)| < ε := by
  filter_upwards [B.eliminate (Z := Z) d he Unit] with K hK
  intro O D U
  have ht : Peak (fun _ : Unit => 0) := ⟨(),fun i hi => (hi (Subsingleton.elim _ _)).elim⟩
  have eq (n : ℕ) : B.integrand (fun _ : Unit => 0) U n =
      fun z => B.R n (O.pos z) * ∏ i, U.F i n z := by
    funext z
    simp [integrand,block]
  simpa only [eq] using hK O D _ ht U

end RemoteBias
end
end Liouville.Residues
