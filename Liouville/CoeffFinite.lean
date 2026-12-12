import Liouville.CoeffRetain
namespace Liouville.Coeff
open Finset Tower Filter Topology
noncomputable section
open scoped Classical
variable {V : Finset ℝ} {Q : Finset ℕ} {Y Z d e j n : ℕ} {p K ε : ℝ}
variable {I G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
  {D : Network ℝ I G} {M : Model P Γ}
  {L ε₀ : ℝ} {S : Finset ℝ} {A : Part D} {r : ℝ → ℚ} {E : Finset I}
  {C N : ℕ}

variable {a : ℝ → ℝ} {b k P₀ t : ℕ} {F δ η : ℝ}

private theorem enough {u e m x v y q s z w d n : ℝ}
    (hu : n*(e-u) ≤ w*v*q^2)
    (he : m ≤ e+z*v)
    (hm : x ≤ m+s*v)
    (hd : d*y*q^2 ≤ x)
    (hv : v ≤ 2*y) (hv' : 0 ≤ v) (hy : 0 ≤ y)
    (hz : s+z ≤ d*q^2/16) (hw : w ≤ n*d/8)
    (hn : 0 < n) (hp : 0 < d) : d/2*y*q^2 ≤ u := by
  have h₁ : x-e ≤ d*q^2/16*(2*y) := by
    have := mul_le_mul hz hv hv' (by positivity)
    linarith
  have h₂ : e-u ≤ d/8*(2*y)*q^2 := by
    apply le_of_mul_le_mul_left _ hn
    apply hu.trans
    apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul hw hv hv' (by positivity))
      (sq_nonneg q))
    exact le_of_eq (by ring)
  linarith only [h₁,h₂,hd,show 0 ≤ d*y*q^2 by positivity]

theorem Mixing.finite (h : Mixing D.vertices Q p Y Z K ε) (H : M.Region D Y Q p L ε₀)
    (hy : 0 < Y) (hs : (A.verts.card:ℝ) ≤ 2*Y) (hk : 0 ≤ K) (he : 0 ≤ ε)
    (sp : Sparse j n C N) (hb : 0 < b) (hj : 0 < j) (hn : 0 < n)
    (hη : 0 ≤ η) (hd : 0 < δ)
    (ha : ∀ i ∈ A.links, Near b η ((D.q i:ℝ)^j*a (D.src i) - (D.p i:ℝ)^j*a (D.dst i)))
    (hP : ∀ q ∈ Q, q ≤ P₀) (hcount : (Nat.log 2 (P₀^k))^(2*k)*A.verts.card < t^k)
    (h₀ : 1 ≤ P₀)
    (hZ : (P₀^k)^(2*j)*2 ≤ Z)
    (hF : 2*((P₀:ℝ)^k)^j*(k*(P₀:ℝ)^(k*j)*(b*η)) ≤ F)
    (small : (b*η + 2*(P₀:ℝ)^j*F)*(((P₀^k)^(2*j)*2:ℕ):ℝ)^2 < 1)
    (cost : ((t + 2*(Nat.log 2 ((P₀^k)^2)+Nat.log 2 ((P₀^k)^(2*j)*2))*Q.card:ℕ):ℝ) ≤
      δ*(Q.card:ℝ)^2/16)
    (mix : 2*K+n*C*ε ≤ n*δ/8)
    (dense : δ*Y*(Q.card:ℝ)^2 ≤ A.links.card) :
    ∃ U ⊆ A.links, δ/2*Y*(Q.card:ℝ)^2 ≤ U.card ∧ Pinned D U (b*N.factorial) F a := by
  obtain ⟨B,hB,hv,hm,r,hr⟩ := core_approx H A ha hP hcount hj hη h₀
  have hR : ∀ x ∈ B.verts, (r x).den ≤ (P₀^k)^(2*j)*2 ∧ |(b:ℝ)*a x-r x| ≤ F :=
    fun x hx => ⟨(hr x hx).1, (hr x hx).2.trans hF⟩
  obtain ⟨E,hE,hl,hc⟩ := thin_compatible (a:=fun x => (b:ℝ)*a x) B H hP hR
    (fun i hi => (ha i (hB hi)).scale_edge) small
  have hsize := (Nat.cast_le.mpr (card_le_card hv)).trans hs
  obtain ⟨U,hU,hu,hp⟩ := h.retain (A:=B) H hy hsize hk he sp hb
    (fun x hx => ⟨(hr x hx).1.trans hZ,(hR x hx).2⟩) hE hc
  refine ⟨U,hU.trans (hE.trans hB),?_,hp⟩
  have hh := Nat.cast_le (α:=ℝ) |>.mpr hl
  have hf := Nat.cast_le (α:=ℝ) |>.mpr hm
  rw [Nat.cast_add,Nat.cast_mul] at hf
  have hfm := hf.trans (add_le_add_left
    (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)) _)
  have hu' := hu.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hsize (by positivity)) (sq_nonneg _))
  rw [Nat.cast_add] at hh
  have hh' : (B.links.card:ℝ) ≤ E.card + ((2*Q.card*Nat.log 2 ((P₀^k)^(2*j)*2):ℕ):ℝ)*(2*Y) := by
    apply hh.trans
    gcongr
    rw [show 2*B.verts.card*Q.card*Nat.log 2 ((P₀^k)^(2*j)*2) =
      2*Q.card*Nat.log 2 ((P₀^k)^(2*j)*2)*B.verts.card by ring,Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left hsize (by positivity)
  apply enough hu' hh' hfm dense le_rfl (by positivity) (by positivity) _ mix
    (by positivity) hd
  rw [← Nat.cast_add]
  exact le_trans (le_of_eq (by congr 1; ring)) cost
end
end Liouville.Coeff
