import Liouville.DirectionSlice
namespace Liouville.Interval
open Fit Finset Residues
noncomputable section
variable {x d L : ℕ} {a : ℝ} (s : Finset (Band a x)) (f : Assignment s d)

def shifted (t : Step L) := (t.val + L).toNat

theorem shift_cast (t : Step L) : (shifted t : ℤ) = t.val + L :=
  Int.toNat_of_nonneg (by have := t.property.1; omega)

theorem dir_mod {r : ℕ} (hc : ∀ i : s, Nat.Coprime (prime s i) r)
    {b c : Box d L} (he : residueDir s f r b = residueDir s f r c) (i : Fin d) :
    shifted (b.val.2 i) ≡ shifted (c.val.2 i) [MOD modulus s f] := by
  have hcop : Nat.Coprime (modulus s f) r := by
    apply Nat.Coprime.prod_left
    intro q hq
    obtain ⟨l,rfl,_⟩ := assigned s f q hq
    exact hc l
  have h : (r:ℤ)*(b.val.2 i).val ≡ (r:ℤ)*(c.val.2 i).val [ZMOD modulus s f] := by
    have h' := congrArg Fin.val (congrFun he i)
    dsimp only [residueDir] at h'
    have hp : (modulus s f:ℤ) ≠ 0 := by exact_mod_cast (modulus_pos s f).ne'
    unfold Int.ModEq
    exact (Int.toNat_of_nonneg (Int.emod_nonneg _ hp)).symm.trans
      ((congrArg (fun n : ℕ => (n:ℤ)) h').trans (Int.toNat_of_nonneg (Int.emod_nonneg _ hp)))
  apply Nat.ModEq.cancel_left_of_coprime hcop
  unfold Nat.ModEq
  apply Int.ofNat_inj.mp
  rw [Int.natCast_emod,Int.natCast_emod,Int.natCast_mul,Int.natCast_mul,
    shift_cast,shift_cast,mul_add,mul_add]
  exact h.add_right _

theorem same_quotient {M i j : ℕ} (hm : i ≡ j [MOD M]) (hq : i/M = j/M) : i = j := by
  unfold Nat.ModEq at hm
  exact (Nat.div_add_mod i M).symm.trans (by rw [hm,hq,Nat.div_add_mod])

theorem base_mod (g w : Row) (z : ℚ) (r start : ℕ)
    (hc : ∀ i : s, Nat.Coprime (prime s i) r) {b c : Box d L}
    (hb : values s f g w z r start b ≠ 0) (hc' : values s f g w z r start c ≠ 0)
    (hd : b.val.2 = c.val.2) : b.val.1.val ≡ c.val.1.val [MOD modulus s f] := by
  rw [Nat.modEq_iff_dvd,modulus,Nat.cast_prod]
  apply Finset.prod_dvd_of_coprime
  · intro i hi j hj hij
    exact ((Nat.coprime_primes (assigned_prime s f i hi) (assigned_prime s f j hj)).mpr hij).isCoprime
  intro q hq
  obtain ⟨i,rfl,A,hA⟩ := assigned s f q hq
  have hv (t : Box d L) (ht : values s f g w z r start t ≠ 0) :
      prime s i ∣ r*(start+(atV t A).val+1) := by
    by_contra hn
    apply ht
    apply prod_eq_zero (mem_univ A)
    simp [hA,atomValue,liftDiv,hn]
  have h := Nat.ModEq.cancel_left_of_coprime (hc i)
    ((Nat.modEq_zero_iff_dvd.mpr (hv b hb)).trans (Nat.modEq_zero_iff_dvd.mpr (hv c hc')).symm)
  have hv' := Nat.ModEq.add_left_cancel (Nat.ModEq.refl start)
    (Nat.ModEq.add_right_cancel (Nat.ModEq.refl 1) h)
  rw [Nat.modEq_iff_dvd,atV_cast,atV_cast,point,point,hd,add_sub_add_right_eq_sub] at hv'
  exact hv'

def sliceSupport (g w : Row) (z : ℚ) (L r start : ℕ) (u : Directions s f) :=
  (univ.filter (fun b : Box d L => residueDir s f r b = u)).filter
    (fun b => values s f g w z r start b ≠ 0)

theorem slice_count (g w : Row) (z : ℚ) (r start : ℕ) (u : Directions s f)
    (hc : ∀ i : s, Nat.Coprime (prime s i) r) :
    (sliceSupport s f g w z L r start u).card ≤
      (2*L / modulus s f + 1)^d * (L / modulus s f + 1) := by
  let M := modulus s f
  let S := sliceSupport s f g w z L r start u
  let e : S → (Fin d → Fin (2*L/M+1)) × Fin (L/M+1) := fun b =>
    (fun i => ⟨shifted (b.val.val.2 i)/M,Nat.lt_succ_of_le (Nat.div_le_div_right (by
      have := (b.val.val.2 i).property.2
      unfold shifted
      omega))⟩,⟨b.val.val.1.val/M,Nat.lt_succ_of_le (Nat.div_le_div_right b.val.val.1.isLt.le)⟩)
  have he : Function.Injective e := by
    intro b c h
    obtain ⟨hd,hq⟩ := Prod.mk.inj h
    obtain ⟨hb,hb'⟩ := mem_filter.mp b.property
    obtain ⟨hc₁,hc₂⟩ := mem_filter.mp c.property
    have hr := (mem_filter.mp hb).2.trans (mem_filter.mp hc₁).2.symm
    have heq : b.val.val.2 = c.val.val.2 := by
      funext i
      have hh := same_quotient (dir_mod s f hc hr i) (congrArg Fin.val (congrFun hd i))
      have hi := congrArg (fun n : ℕ => (n:ℤ)) hh
      dsimp only at hi
      rw [shift_cast,shift_cast] at hi
      exact Subtype.ext (add_right_cancel hi)
    exact Subtype.ext (Subtype.ext (Prod.ext (Fin.ext (same_quotient
      (base_mod s f g w z r start hc hb' hc₂ heq) (congrArg Fin.val hq))) heq))
  simpa [S,M,Fintype.card_fun] using Fintype.card_le_of_injective e he

theorem slice_density (g w : Row) (z : ℚ) (r start : ℕ) (u : Directions s f)
    (hc : ∀ i : s, Nat.Coprime (prime s i) r) (hm : modulus s f ≤ L) :
    (sliceSupport s f g w z L r start u).card * (modulus s f * Fintype.card (Directions s f))
      ≤ 2 * cost d * Fintype.card (Box d L) := by
  let M := modulus s f
  have hl := (modulus_pos s f).trans_le hm
  have hh (n : ℕ) : (n/M+1)*M ≤ n+L := by
    rw [add_mul,one_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) hm
  have h1 : (2*L/M+1)*M ≤ 3*L := by have := hh (2*L); omega
  have h2 : (L/M+1)*M ≤ 2*L := by have := hh L; omega
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
  apply (Nat.mul_le_mul_right _ (slice_count s f g w z r start u hc)).trans
  calc
    _ = ((2*L/M+1)*M)^d * ((L/M+1)*M) := by unfold M; rw [mul_pow]; ring
    _ ≤ (3*L)^d * (2*L) := by gcongr
    _ = 2*3^d * L^(d+1) := by rw [mul_pow,pow_succ]; ring
    _ ≤ 2*3^d * ((d+1)*side d L)^(d+1) := by gcongr; exact side_scale _ _
    _ = 2 * cost d * side d L^(d+1) := by rw [mul_pow,cost]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (count_lower d hl)

end
end Liouville.Interval
