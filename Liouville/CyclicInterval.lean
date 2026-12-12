import Liouville.CyclicForms
import Mathlib.Data.ZMod.Basic
namespace Liouville.Residues.Cyclic
open Finset
noncomputable section
variable {N M k : ℕ} [NeZero N]

def pad (M : ℕ) (f : ℕ → ℝ) (x : ZMod N) : ℝ := if x.val < M then f x.val else 0

theorem sum_pad (hm : M ≤ N) (f : ℕ → ℝ) :
    ∑ x : ZMod N, pad M f x = ∑ x ∈ range M, f x := by
  unfold pad
  rw [← sum_filter]
  apply sum_bij (fun x _ => x.val)
  · exact fun _ h => mem_range.mpr (mem_filter.mp h).2
  · exact fun _ _ _ _ h => ZMod.val_injective N h
  · intro i hi
    have ht := mem_range.mp hi
    have e := ZMod.val_natCast_of_lt (ht.trans_le hm)
    exact ⟨↑i,mem_filter.mpr ⟨mem_univ _,by rwa [e]⟩,e⟩
  · intros; rfl

def liftInput (M : ℕ) (b : Fin k → ℕ → ℝ) (i : Fin k) (x : ZMod N) :=
  if i.val = 0 ∧ M ≤ x.val then 0 else b i x.val

theorem lifted (hk : 0 < k) (hn : k*M ≤ N) (b : Fin k → ℕ → ℝ)
    {q : ℕ} (hq : q < M) (x : ZMod N) :
    (∏ i, liftInput M b i (x + (i.val:ZMod N) * (q:ZMod N))) =
    pad M (fun a => ∏ i, b i (a+i.val*q)) x := by
  unfold pad
  split
  next hx =>
    apply prod_congr rfl
    intro i _
    have h : x.val+i.val*q < N := by
      have hi := Nat.mul_le_mul_right M i.isLt
      rw [Nat.succ_mul] at hi
      have hq' := Nat.mul_le_mul_left i.val hq.le
      omega
    have e : (x + (i.val:ZMod N) * (q:ZMod N)).val = x.val+i.val*q := by
      simpa using ZMod.val_natCast_of_lt h
    unfold liftInput
    rw [e,if_neg]
    rintro ⟨hi,hx'⟩
    simp [hi,hx.not_ge] at hx'
  next hx =>
    apply prod_eq_zero (mem_univ (⟨0,hk⟩ : Fin k))
    simp [liftInput,le_of_not_gt hx]

def raw (M : ℕ) (b : Fin k → ℕ → ℝ) (f : ℕ → ℝ) :=
  ∑ q ∈ range M, f q * ∑ a ∈ range M, ∏ i, b i (a+i.val*q)

theorem embed (hk : 0 < k) (hn : k*M ≤ N) (b : Fin k → ℕ → ℝ) (f : ℕ → ℝ) :
    forms univ (fun i : Fin k => (i.val:ZMod N)) (liftInput M b) (pad M f) =
    raw M b f / N / N := by
  have hm := (Nat.le_mul_of_pos_left M hk).trans hn
  unfold forms
  rw [swap]
  change (∑ q : ZMod N, (∑ x : ZMod N, pad M f q * ∏ i, liftInput M b i
    (x + (i.val:ZMod N)*q)) / Fintype.card (ZMod N)) / Fintype.card (ZMod N) = _
  rw [ZMod.card,← sum_div]
  unfold raw
  rw [← sum_pad hm (fun q => f q * ∑ a ∈ range M, ∏ i, b i (a+i.val*q))]
  congr 2
  apply sum_congr rfl
  intro q _
  rw [← mul_sum]
  by_cases h : q.val < M
  · have hh (x : ZMod N) := lifted hk hn b h x
    simp only [ZMod.natCast_zmod_val] at hh
    simp_rw [hh]
    rw [sum_pad hm]
    simp [pad,h]
  · simp [pad,h]

/-- The factor M/N² is for weights on the interval normalized as probability
masses. The second variable has M translates. -/
def SmallCube (k M N : ℕ) [NeZero N] (f : ℕ → ℝ) (δ : ℝ) :=
  cube k (pad M f : ZMod N → ℝ) ≤ (δ*M/N/N)^(2^k)

theorem raw_bound (hk : 0 < k) (hn : k*M ≤ N) (b : Fin k → ℕ → ℝ)
    (hb : ∀ i a, |b i a| ≤ 1) {f : ℕ → ℝ} {δ : ℝ} (hd : 0 ≤ δ)
    (hc : SmallCube k M N f δ) : |raw M b f| ≤ δ*M := by
  have hu (i : Fin k) (x : ZMod N) : |liftInput M b i x| ≤ 1 := by
    unfold liftInput
    split
    · simp
    exact hb _ _
  have h := von_neumann univ (fun i : Fin k => (i.val:ZMod N)) (liftInput M b) hu (pad M f)
  rw [embed hk hn,card_univ,Fintype.card_fin] at h
  have he : Even (2^k : ℕ) := Even.pow_of_ne_zero (by decide) hk.ne'
  have hh := (pow_le_pow_iff_left₀ (abs_nonneg (raw M b f / N / N))
    (by positivity : 0 ≤ δ*M/N/N) (by positivity : (2:ℕ)^k ≠ 0)).mp
    (by rw [he.pow_abs]; exact h.trans hc)
  have hp : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  rwa [abs_div,abs_div,abs_of_pos hp,div_le_div_iff_of_pos_right hp,
    div_le_div_iff_of_pos_right hp] at hh

end
end Liouville.Residues.Cyclic
