import Liouville.DirectionSliceBridge
namespace Liouville.Interval
open Fit Finset Residues
noncomputable section
variable {x d L N : ℕ} {a : ℝ} (s : Finset (Band a x)) (f : Assignment s d)

def origin (r start : ℕ) (b : Box d L) := r*(start+b.val.1.val+1)

theorem physical_vertex (r start : ℕ) (b : Box d L) (A : Vertex d) :
    ((r*(start+(atV b A).val+1):ℕ):ℤ) =
      (origin r start b:ℤ) + ∑ i ∈ A, (r:ℤ)*(b.val.2 i).val := by
  unfold origin
  push_cast
  rw [atV_cast,point,← mul_sum]
  ring

theorem common_origin (g w : Row) (z : ℚ) (r start p offset : ℕ)
    (b : Box d L) (c : Box d N)
    (hb : values s f g w z r start b ≠ 0) (hc : values s f g w z p offset c ≠ 0)
    (hd : residueDir s f r b = residueDir s f p c) :
    origin r start b ≡ origin p offset c [MOD modulus s f] := by
  have hv (i : s) (A : Vertex d) (hA : f (vertexEquiv d A) = some i)
      {l : ℕ} (k y : ℕ) (t : Box d l) (ht : values s f g w z k y t ≠ 0) :
      prime s i ∣ k*(y+(atV t A).val+1) := by
    by_contra hn
    apply ht
    apply prod_eq_zero (mem_univ A)
    simp [hA,atomValue,liftDiv,hn]
  rw [Nat.modEq_iff_dvd,modulus,Nat.cast_prod]
  apply Finset.prod_dvd_of_coprime
  · intro i hi j hj hij
    exact ((Nat.coprime_primes (assigned_prime s f i hi) (assigned_prime s f j hj)).mpr hij).isCoprime
  intro q hq
  have hqM : (q:ℤ) ∣ modulus s f := by
    exact_mod_cast (dvd_prod_of_mem (fun i : ℕ => i) hq)
  obtain ⟨i,rfl,A,hA⟩ := assigned s f q hq
  have h := (Nat.modEq_zero_iff_dvd.mpr (hv i A hA r start b hb)).trans
    (Nat.modEq_zero_iff_dvd.mpr (hv i A hA p offset c hc)).symm
  rw [Nat.modEq_iff_dvd,physical_vertex,physical_vertex,← Int.modEq_iff_dvd] at h
  apply Int.modEq_iff_dvd.mp
  apply Int.ModEq.add_right_cancel _ h
  apply Int.ModEq.of_dvd hqM
  rw [Int.modEq_iff_dvd,← sum_sub_distrib]
  apply dvd_sum
  intro j _
  rw [← Int.modEq_iff_dvd]
  have h' := congrArg Fin.val (congrFun hd j)
  dsimp only [residueDir] at h'
  have hp : (modulus s f:ℤ) ≠ 0 := by exact_mod_cast (modulus_pos s f).ne'
  unfold Int.ModEq
  exact (Int.toNat_of_nonneg (Int.emod_nonneg _ hp)).symm.trans
    ((congrArg (fun n : ℕ => (n:ℤ)) h').trans (Int.toNat_of_nonneg (Int.emod_nonneg _ hp)))

def linearTerm (A : Vertex d) (u : ℤ) (v : Fin d → ℤ) := u + ∑ i ∈ A, v i

theorem affine_division {M q : ℕ} (hq : 0 < q) (hm : q ∣ M) (A : Vertex d)
    (u y : ℤ) (v h : Fin d → ℤ) (t : ℕ) (ht : q ∣ t)
    (he : (t:ℤ) = linearTerm A (u+M*y) (fun i => v i + M*h i)) :
    ((t/q:ℕ):ℤ) = linearTerm A u v / q + ((M/q:ℕ):ℤ)*linearTerm A y h := by
  have h1 : (t:ℤ) = linearTerm A u v + M*linearTerm A y h := by
    rw [he]
    unfold linearTerm
    rw [sum_add_distrib,← mul_sum]
    ring
  have h2 : (q:ℤ)*((t/q:ℕ):ℤ) = t := by exact_mod_cast Nat.mul_div_cancel' ht
  have h3 : (q:ℤ)*((M/q:ℕ):ℤ) = M := by exact_mod_cast Nat.mul_div_cancel' hm
  have h4 : (q:ℤ) ∣ linearTerm A u v := by
    use ((t/q:ℕ):ℤ) - ((M/q:ℕ):ℤ)*linearTerm A y h
    rw [mul_sub,← mul_assoc,h2,h3,h1,add_sub_cancel_right]
  apply mul_left_cancel₀ (by exact_mod_cast hq.ne' : (q:ℤ) ≠ 0)
  rw [h2,mul_add,Int.mul_ediv_cancel' h4,← mul_assoc,h3,h1]

theorem divided_site (g w : Row) (z : ℚ) (r start : ℕ) (b : Box d L)
    (hb : values s f g w z r start b ≠ 0)
    (A : Vertex d) (i : s) (hi : f (vertexEquiv d A) = some i) :
    let M := modulus s f
    let q := prime s i
    let h := fun j => (r:ℤ)*(b.val.2 j).val
    ((r*(start+(atV b A).val+1)/q:ℕ):ℤ) =
      linearTerm A ((origin r start b:ℤ) % M) (fun j => h j % M) / q +
        ((M/q:ℕ):ℤ)*linearTerm A ((origin r start b:ℤ) / M) (fun j => h j / M) := by
  have hq : prime s i ∈ primesOf s f :=
    mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,mem_image.mpr
      ⟨vertexEquiv d A,mem_univ _,hi⟩⟩,rfl⟩
  have ht : prime s i ∣ r*(start+(atV b A).val+1) := by
    by_contra hn
    apply hb
    apply prod_eq_zero (mem_univ A)
    simp [hi,atomValue,liftDiv,hn]
  dsimp only
  apply affine_division (prime_pos s i) (dvd_prod_of_mem (fun q => q) hq) _ _ _ _ _ _ ht
  simp only [Int.emod_add_mul_ediv,linearTerm,modulus]
  exact physical_vertex r start b A

end
end Liouville.Interval
