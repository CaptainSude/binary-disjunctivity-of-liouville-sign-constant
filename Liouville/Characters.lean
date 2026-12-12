import Liouville.Rigidity
namespace Liouville.Subgrid
open Finset
noncomputable section
variable {I : Type} {d : I → ℕ}

def radius (D : ℕ) (N L R : ℝ) (d : I → ℕ) (i : I) :=
  L * R^(D-d i) / N^d i

/-- Bounds before elimination. L controls the coefficient errors after
undoing the grid spacing. C controls the integer translation entries. -/
structure Bounds (D K : ℕ) (N L C : ℝ) (d : I → ℕ) (q : ℕ)
    (A : ∀ i, Row d i) (x : I → ℝ) : Prop where
  degree : ∀ i, d i ≤ D
  size : ∀ i, (A i).support.card ≤ K
  entry : ∀ i j, j ∈ (A i).support →
    |((A i).entry j:ℝ)| * N^d i ≤ C*N^d j
  approx : ∀ i, Near ((q:ℝ)^d i * (A i).value x) ((q:ℝ)^d i * (L / N^d i))

theorem Bounds.smooth {D K q : ℕ} {N L C : ℝ} {A : ∀ i, Row d i} {x : I → ℝ}
    (h : Bounds D K N L C d q A x) (hn : 0 < N) (hl : 0 ≤ L) (hc : 0 ≤ C) :
    Smooth d q A x (radius D N L (1+K*C) d) := by
  let R := 1+(K:ℝ)*C
  have hr : 1 ≤ R := le_add_of_nonneg_right (by positivity)
  have hr' : 0 < R := by linarith
  intro i
  refine ⟨_,h.approx i,?_⟩
  by_cases he : (A i).support.Nonempty
  · obtain ⟨k,hk⟩ := he
    have hlt := (A i).higher k hk
    have hdk := h.degree k
    let b := D-d i-1
    have hb : D-d i = b+1 := by unfold b; omega
    have ht (j : I) (hj : j ∈ (A i).support) :
        |((A i).entry j:ℝ)| * radius D N L R d j ≤ C*L*R^b/N^d i := by
      have hp : D-d j ≤ b := by have := (A i).higher j hj; unfold b; omega
      have hpow := pow_le_pow_right₀ hr hp
      unfold radius
      rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        _ = (|((A i).entry j:ℝ)| * N^d i) * (L * R^(D-d j)) := by ring
        _ ≤ (C*N^d j) * (L * R^b) := mul_le_mul (h.entry i j hj)
          (mul_le_mul_of_nonneg_left hpow hl) (by positivity) (by positivity)
        _ = _ := by ring
    have hs := sum_le_card_nsmul _ _ _ ht
    rw [nsmul_eq_mul] at hs
    have hs' := hs.trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (h.size i)) (by positivity))
    refine (add_le_add_left hs' (L/N^d i)).trans ?_
    change L/N^d i + K*(C*L*R^b/N^d i) ≤ L*R^(D-d i)/N^d i
    rw [hb,pow_succ,← mul_div_assoc,← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hx := mul_le_mul_of_nonneg_left (one_le_pow₀ (n := b) hr) hl
    unfold R at *
    linarith
  · unfold Row.cost
    rw [not_nonempty_iff_eq_empty.mp he]
    simp only [sum_empty,add_zero,radius]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hl (one_le_pow₀ hr))
      (by positivity)

theorem spacing {N L R : ℝ} {D p q Y k : ℕ} (hr : 1 ≤ R) (hl : 1 ≤ L)
    (hp : p ≤ Y) (hq : q ≤ Y) (hk : 1 ≤ k)
    (large : 2*L*R^D*(Y:ℝ)^2 < N) :
    2*(p:ℝ)^k*(q:ℝ)^k*(L*R^(D-k)/N^k) < 1 := by
  have hR : 0 < R := by linarith
  have hL : 0 < L := by linarith
  have hn : 0 < N := lt_of_le_of_lt (by positivity) large
  have hpq : (p:ℝ)*q ≤ (Y:ℝ)^2 := by
    rw [sq]
    exact mul_le_mul (Nat.cast_le.mpr hp) (Nat.cast_le.mpr hq) (by positivity) (by positivity)
  have he : 1 ≤ 2*L*R^D :=
    one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hr)
  have ht : 2*L*R^(D-k) ≤ (2*L*R^D)^k :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (Nat.sub_le D k))
      (by positivity : 0 ≤ 2*L)).trans (le_self_pow₀ he (by omega))
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul]
  calc
    _ = 2*L*R^(D-k)*((p:ℝ)*q)^k := by rw [mul_pow]; ring
    _ ≤ (2*L*R^D)^k * ((Y:ℝ)^2)^k :=
      mul_le_mul ht (pow_le_pow_left₀ (by positivity) hpq k) (by positivity) (by positivity)
    _ < _ := by rw [← mul_pow]; exact pow_lt_pow_left₀ large (by positivity) (by omega)

/-- If more bad primes than possible horizontal characters survive, one
character is smooth on the original box. The rows can differ at every prime. -/
theorem common_character {H : Type} [Fintype H] {D K Y : ℕ} {N L C : ℝ}
    (hn : 0 < N) (hl : 1 ≤ L) (hc : 0 ≤ C) (hd : ∀ i, 1 ≤ d i)
    (large : 2*L*(1+(K:ℝ)*C)^D*(Y:ℝ)^2 < N)
    (bad : Finset ℕ) (prime : ∀ p ∈ bad, Nat.Prime p) (size : ∀ p ∈ bad, p ≤ Y)
    (x : H → I → ℝ)
    (witness : ∀ p ∈ bad, ∃ h : H, ∃ A : ∀ i, Row d i, Bounds D K N L C d p A (x h))
    (many : Fintype.card H < bad.card) :
    ∃ h : H, ∀ i, Near (x h i) (radius D N L (1+K*C) d i) := by
  classical
  choose χ A hA using witness
  have he : ¬ Function.Injective (fun p : ↥bad => χ p p.property) := by
    intro hi
    have hu := Fintype.card_le_of_injective _ hi
    simp only [Fintype.card_coe] at hu
    omega
  unfold Function.Injective at he
  push_neg at he
  obtain ⟨p,q,eq,ne⟩ := he
  have h₁ := hA p p.property
  have h₂ := hA q q.property
  rw [← eq] at h₂
  have hp := prime p p.property
  have hq := prime q q.property
  refine ⟨χ p p.property,descend D h₁.degree hp.pos hq.pos
    ((Nat.coprime_primes hp hq).mpr (fun h => ne (Subtype.ext h))) ?_
    (h₁.smooth hn (by linarith) hc) (h₂.smooth hn (by linarith) hc)⟩
  intro i
  exact spacing (le_add_of_nonneg_right (by positivity)) hl (size p p.property)
    (size q q.property) (hd i) large
end
end Liouville.Subgrid
