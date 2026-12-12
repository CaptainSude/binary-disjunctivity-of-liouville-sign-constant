import Liouville.ReindexRoom
namespace Liouville.Interval
open Finset
noncomputable section
variable {x T p d : ℕ} (j : Index x T) (hp : 0 < p)

def first (j : Index x T) := j.val*T-1

include hp in
theorem site_range (n : Fin (size j p)) :
    first j < p*(offset j p+n.val+1) ∧ p*(offset j p+n.val+1) ≤ first j + T := by
  have hn := n.isLt
  change n.val < (first j + T)/p - first j/p at hn
  change first j < p*(first j/p+n.val+1) ∧ p*(first j/p+n.val+1) ≤ first j + T
  constructor
  · exact (Nat.lt_mul_div_succ (first j) hp).trans_le (Nat.mul_le_mul_left p (by omega))
  rw [mul_comm p,← Nat.le_div_iff_mul_le hp]
  omega

def embedX (b : Box d (size j p)) : ℤ := (origin p (offset j p) b:ℤ) - first j - 1

def embedH (b : Box d (size j p)) (i : Fin d) : ℤ := (p:ℤ)*(b.val.2 i).val

theorem embed_term (b : Box d (size j p)) (A : Vertex d) :
    linearTerm A (embedX j b) (embedH j b) =
      ((p*(offset j p+(atV b A).val+1):ℕ):ℤ) - first j - 1 := by
  rw [physical_vertex]
  unfold linearTerm embedX embedH
  ring

include hp in
theorem embed_valid (b : Box d (size j p)) (A : Vertex d) :
    0 ≤ linearTerm A (embedX j b) (embedH j b) ∧
      linearTerm A (embedX j b) (embedH j b) < T := by
  rw [embed_term]
  have h := site_range j hp (atV b A)
  omega

def embedCube (hp : 0 < p) (b : Box d (size j p)) : Box d T :=
  packBox _ _ (embed_valid j hp b)

theorem embed_site (b : Box d (size j p)) (A : Vertex d) :
    first j + (atV (embedCube j hp b) A).val + 1 = p*(offset j p+(atV b A).val+1) := by
  have hn : 0 ≤ embedX j b := by simpa [linearTerm] using (embed_valid j hp b ∅).1
  have h := atV_cast (embedCube j hp b) A
  change _ = ((embedX j b).toNat:ℤ) + ∑ i ∈ A, embedH j b i at h
  rw [Int.toNat_of_nonneg hn,← linearTerm,embed_term] at h
  omega

theorem embed_injective : Function.Injective (embedCube (d := d) j hp) := by
  intro b c h
  obtain ⟨hx,hh⟩ := pack_inj h
  unfold embedX origin at hx
  have he := Nat.eq_of_mul_eq_mul_left hp (Int.ofNat_inj.mp (sub_left_inj.mp (sub_left_inj.mp hx)))
  apply Subtype.ext
  apply Prod.ext
  · exact Fin.ext (by omega)
  funext i
  exact Subtype.ext (mul_left_cancel₀ (by omega : (p:ℤ) ≠ 0) (congrFun hh i))

def onGrid (p : ℕ) (c : Box d T) :=
  p ∣ first j+c.val.1.val+1 ∧ ∀ i, (p:ℤ) ∣ (c.val.2 i).val

theorem embed_onGrid (b : Box d (size j p)) : onGrid j p (embedCube j hp b) := by
  refine ⟨?_,fun i => ⟨(b.val.2 i).val,rfl⟩⟩
  have h := embed_site j hp b ∅
  have he (c : Box d T) : (atV c ∅).val = c.val.1.val := by simp [atV,point]
  rw [he] at h
  exact ⟨_,h⟩

include hp in
theorem site_decode (y : ℤ) (n : Fin T)
    (h : (p:ℤ)*(offset j p+y+1) = first j+(n.val:ℤ)+1) :
    0 ≤ y ∧ y < size j p := by
  have hx := Nat.mul_div_le (first j) p
  have hy := Nat.lt_mul_div_succ (first j + T) hp
  have ha : (p:ℤ)*offset j p ≤ first j := by exact_mod_cast hx
  have hb : (first j:ℤ)+T < (p:ℤ)*(((first j+T)/p:ℕ)+1:ℤ) := by exact_mod_cast hy
  have hn : (n.val:ℤ) < T := by omega
  have h1 : (offset j p:ℤ) < offset j p+y+1 := by
    apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℤ) ≤ p)
    omega
  have h2 : (offset j p:ℤ)+y+1 < (((first j+T)/p:ℕ)+1:ℤ) := by
    apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℤ) ≤ p)
    omega
  change 0 ≤ y ∧ y < (((first j+T)/p-offset j p:ℕ):ℤ)
  omega

theorem embed_surjective (c : Box d T) (hc : onGrid j p c) :
    ∃ b : Box d (size j p), embedCube j hp b = c := by
  obtain ⟨⟨t,ht⟩,hh⟩ := hc
  choose h he using hh
  let y := (t:ℤ)-offset j p-1
  have hv (A : Vertex d) : 0 ≤ linearTerm A y h ∧ linearTerm A y h < size j p := by
    apply site_decode j hp _ (atV c A)
    have hx : (first j:ℤ)+c.val.1.val+1 = (p:ℤ)*t := by exact_mod_cast ht
    rw [atV_cast,point]
    simp_rw [he]
    rw [← mul_sum]
    unfold linearTerm y
    linarith
  let b := packBox (L := size j p) y h hv
  have hy : 0 ≤ y := by simpa [linearTerm] using (hv ∅).1
  have hz : offset j p + b.val.1.val + 1 = t := by
    change offset j p + y.toNat + 1 = t
    unfold y at *
    omega
  refine ⟨b,Subtype.ext (Prod.ext (Fin.ext ?_) (funext fun i => Subtype.ext (he i).symm))⟩
  change (embedX j b).toNat = c.val.1.val
  rw [embedX,origin,hz,← ht]
  omega

end
end Liouville.Interval
