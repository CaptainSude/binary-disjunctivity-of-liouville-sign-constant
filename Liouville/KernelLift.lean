import Liouville.KernelSystem
namespace Liouville.Subgrid
open Interval
noncomputable section
variable {G : Type} [Group G] {k d m N : ℕ} {C : ℝ}

structure Horizontal (S : System k G) (d m : ℕ) (C : ℝ) where
  D : Direction G
  rank : ℕ
  period : D.line m ∈ S.lattice
  lip : ∀ φ ∈ S.tests, ∀ t u w,
    |φ (D.line t * w) - φ (D.line u * w)| ≤ C*|t-u|
  lift : ∀ c : Index k d → ℝ, supports rank c →
    (fun n : Fin k → ℕ => D.line (poly c (fun i => n i))) ∈ S.paths

namespace Horizontal
variable {S : System k G} (U : Horizontal S d m C)
    {g : Path k G} {φ : G → ℝ} {a : Index k d → ℤ} {v : Index k d → ℝ}

def Reads (g : Path k G) (c : Index k d → ℝ) :=
  supports U.rank c ∧ ∃ t : ℝ, ∀ n : Fin k → ℕ,
    U.D.χ (g n) = t + poly c (fun i => n i)

theorem integer_path (ha : supports U.rank a) :
    (fun x : Fin k → ℕ => U.D.line (fiberValue a x)) ∈ S.paths := by
  have hs : supports U.rank (fun i => (a i:ℝ)) :=
    fun i hi => by simp [ha i hi]
  simpa only [fiberValue,intPoly,Int.cast_sum,Int.cast_mul,Int.cast_prod,Int.cast_pow,
    Int.cast_natCast,poly,monomial] using U.lift _ hs

theorem smooth_path (hn : 0 < N) (hv : supports U.rank v) (t : ℝ) :
    (fun x : Fin k → ℕ => U.D.line (t + smoothValue N v x)) ∈ S.paths := by
  let w := fun i => v i / (N:ℝ)^order i
  have hs : supports U.rank w := fun i hi => by simp [w,hv i hi]
  have hp : 0 < (N:ℝ) := by exact_mod_cast hn
  have he (x : Fin k → ℕ) : smoothValue N v x = poly w (fun i => x i) := by
    simpa only [w,div_mul_cancel₀ _ (pow_ne_zero _ hp.ne'),smoothValue] using
      (rescale w hp (fun i => (x i:ℝ))).symm
  simp_rw [he,U.D.mul]
  exact S.paths.mul_mem (S.const _) (U.lift _ hs)

theorem residual_path (hn : 0 < N) (hg : g ∈ S.paths)
    (ha : supports U.rank a) (hv : supports U.rank v) (t : ℝ) (c : G) :
    (fun x => Direction.conjugate c (U.D.residual (g x) (fiberValue a x)
      (t + smoothValue N v x))) ∈ S.paths :=
  S.conjugate_path c (S.paths.mul_mem
    (S.paths.mul_mem (S.paths.inv_mem (U.smooth_path hn hv t)) hg)
    (S.paths.inv_mem (U.integer_path ha)))

theorem model (hm : 0 < m) (hn : 0 < N) (hg : g ∈ S.paths) (hφ : φ ∈ S.tests)
    (ha : supports U.rank a) (hv : supports U.rank v) (t : ℝ)
    (he : ∀ n, U.D.χ (g n) = fiberValue a n + (t + smoothValue N v n)) :
    FiberModel (S.lower U.D m).family m N C (fun n => φ (g n)) a v := by
  intro y _
  let j := fiberValue a y % (m:ℤ)
  let b := fun x => t + smoothValue N v x
  let c := U.D.line j
  let h := fun x => Direction.conjugate c (U.D.residual (g x) (fiberValue a x) (b x))
  have hh : ∀ x, h x ∈ U.D.kernel := fun x => U.D.reduced _ _ _ _ (he x)
  have hmem : h ∈ S.paths := U.residual_path hn hg ha hv t c
  refine ⟨_,S.bounded_translate U.D hm U.period hφ hmem hh (b y+j),fun x _ hx => ?_⟩
  have hx' : fiberValue a x % (m:ℤ) = j := hx
  have hval : φ (g x) = φ (U.D.line (b x)*c*h x) :=
    U.D.evaluate S.lattice m (by simpa using U.period) φ (S.invariant φ hφ) _ _ _ _ hx'
  dsimp only
  rw [hval,U.D.mul (b y),mul_assoc,mul_assoc (U.D.line (b y))]
  have hh' := U.lip φ hφ (b x) (b y) (c*h x)
  simpa only [b,c,add_sub_add_left_eq_sub] using hh'

theorem freeze_split {c : Index k d → ℝ} {L ε : ℝ} {J : ℕ}
    (hm : 0 < m) (hn : 0 < N) (hj : 0 < J) (hc : 0 ≤ C) (hl : 1 ≤ L)
    (hg : g ∈ S.paths) (hφ : φ ∈ S.tests)
    (hr : U.Reads g c) (hs : SplitAt N L c)
    (hcost : C*(Fintype.card (Index k d) *
      ((allowance k d L*(scale k d)^(k*d))*((1/(J:ℝ))*(k*d:ℕ)))) ≤ ε) :
    Freezes (S.lower U.D m).family m J N ε (fun n => φ (g n)) := by
  obtain ⟨hc',t,he⟩ := hr
  obtain ⟨a,v,hv,h⟩ := hs
  have hv' := cut_bound (v := v) (by
    have hl' := allowance_pos hl k d
    unfold scale
    positivity) hv U.rank
  have he' (n : Fin k → ℕ) : U.D.χ (g n) =
      fiberValue (cutDegree U.rank a) n + (t + smoothValue N (cutDegree U.rank v) n) := by
    have ht := supported_split hn hc' h (fun i => (n i:ℤ))
    simp only [Int.cast_natCast] at ht
    rw [he,ht]
    unfold fiberValue smoothValue
    ring
  exact fiber_freeze (S.lower U.D m).stable hm hn hj hc hv'
    (U.model hm hn hg hφ (cut_support _ _) (cut_support _ _) t he') hcost

end Horizontal
end
end Liouville.Subgrid
