import Liouville.CoeffLinear
import Liouville.CoeffRootsAll
namespace Liouville.Coeff
open Finset Tower Filter Topology
noncomputable section
open scoped Classical
variable {V : Finset ℝ} {Q : Finset ℕ} {Y Z d e j n : ℕ} {p K ε : ℝ}
variable {I G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
  {D : Network ℝ I G} {M : Model P Γ}
  {L ε₀ : ℝ} {S : Finset ℝ} {A : Part D} {r : ℝ → ℚ} {E : Finset I}
  {C N : ℕ}

def Sparse (j n C N : ℕ) :=
  ∀ d : ℕ, N < d → ∃ (e : ℕ) (_ : NeZero e),
    e ∣ d ∧ (roots e j).card ≤ C ∧ n*(roots e j).card ≤ Nat.totient e

theorem Mixing.thin (h : Mixing S Q p Y Z K ε)
    (hv : V ⊆ S) (hy : 0 < Y) (hs : (V.card:ℝ) ≤ 2*Y)
    (hk : 0 ≤ K) (he : 0 ≤ ε) (hz : e ≤ Z) [NeZero e] (b : ℝ → (ZMod e)ˣ)
    (hb : (roots e j).card ≤ C) (hr : n*(roots e j).card ≤ Nat.totient e) :
    n*((powered V Q p e j b).card:ℝ) ≤
      (2*K+n*C*ε)*V.card*(Q.card:ℝ)^2 := by
  have hp := Nat.pos_of_ne_zero (NeZero.ne e)
  have hq : 0 < (e.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hp)
  have hh : (n:ℝ)*(roots e j).card ≤ (e.totient:ℝ) := by exact_mod_cast hr
  apply (mul_le_mul_of_nonneg_left (h.powered_bound hv hp hz j b) (Nat.cast_nonneg n)).trans
  rw [← mul_assoc,mul_add,add_mul,add_mul]
  apply add_le_add
  · rw [← mul_div_assoc,div_le_iff₀ hq]
    apply le_trans (mul_le_mul_of_nonneg_right hh (by positivity))
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hs
      (show 0 ≤ e.totient*K*V.card*(Q.card:ℝ)^2 by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hb) (Nat.cast_nonneg (α:=ℝ) n))
    (by positivity))
  exact le_of_eq (by ring)

def cell (V : Finset ℝ) (r : ℝ → ℚ) (d : ℕ) := V.filter fun x => (r x).den = d

def fibre (D : Network ℝ I G) (E : Finset I) (r : ℝ → ℚ) (d : ℕ) :=
  E.filter fun i => (r (D.src i)).den = d

def Compatible (D : Network ℝ I G) (E : Finset I) (r : ℝ → ℚ) (j : ℕ) :=
  ∀ i ∈ E, (r (D.src i)).den = (r (D.dst i)).den ∧
    (D.p i).Coprime (r (D.dst i)).den ∧ (D.q i).Coprime (r (D.src i)).den ∧
    ∀ e : ℕ, e ∣ (r (D.src i)).den →
      (D.q i:ZMod e)^j*(r (D.src i)).num = (D.p i:ZMod e)^j*(r (D.dst i)).num

theorem count_fibre (H : M.Region D Y Q p L ε₀)
    (hs : E ⊆ A.links) (hc : Compatible D E r j) (hd : e ∣ d) :
    (fibre D E r d).card ≤
      (powered (cell A.verts r d) Q p e j (fun x => numerator (r x) e)).card := by
  apply card_le_card_of_injOn (fun i => ((D.src i,D.dst i),(D.p i,D.q i)))
  · intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    obtain ⟨hh,hp,hq,ht⟩ := hc i hi
    obtain ⟨hx,hy⟩ := A.endpoints _ (hs hi)
    have hv := A.esub (hs hi)
    have ha : e ∣ (r (D.src i)).den := he.symm ▸ hd
    have hb : e ∣ (r (D.dst i)).den := (hh.symm.trans he).symm ▸ hd
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr
      ⟨mem_filter.mpr ⟨hx,he⟩,mem_filter.mpr ⟨hy,hh.symm.trans he⟩⟩,
      mem_product.mpr (H.labels _ hv)⟩,H.narrow i hv⟩,
      hp.of_dvd_right hb,hq.of_dvd_right ha,?_⟩
    simp only [numerator_val ha,numerator_val hb]
    exact ht e ha
  intro i hi l hl he
  simp only [Prod.mk.injEq] at he
  exact H.distinct i (A.esub (hs (mem_filter.mp hi).1)) l (A.esub (hs (mem_filter.mp hl).1))
    he.1.1 he.1.2 he.2.1 he.2.2
end
end Liouville.Coeff
