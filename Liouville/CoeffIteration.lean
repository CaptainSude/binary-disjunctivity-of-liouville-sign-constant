import Liouville.CoeffWalk
import Liouville.CoeffCorePrimes
import Liouville.CoeffMultiplicity

namespace Liouville.Coeff
open Finset Tower Replicate
noncomputable section
open scoped Classical
variable {V I G : Type} {D : Network V I G} {A : Part D}
  {Pr : Finset ℕ} {P k L j m : ℕ} {ε : ℝ} {a : V → ℝ} {x : V} {z w : Label V}

/-- The endpoint, reduced product ratio, and accumulated congruence
carried by a label at depth m from the starting vertex x. -/
structure WalkLabel (A : Part D) (P j : ℕ) (ε : ℝ) (a : V → ℝ)
    (x : V) (m : ℕ) (z : Label V) : Prop where
  mem : z.1 ∈ A.verts
  posU : 0 < z.2.1
  posV : 0 < z.2.2
  leU : z.2.1 ≤ P^m
  leV : z.2.2 ≤ P^m
  reduced : z.2.1.Coprime z.2.2
  step : Step j (m*(P:ℝ)^(m*j)*ε) (a x) (a z.1) z.2.1 z.2.2

theorem WalkLabel.start (hx : x ∈ A.verts) :
    WalkLabel A P j ε a x 0 (x,1,1) := by
  refine ⟨hx,one_pos,one_pos,by simp,by simp,by simp,?_⟩
  simpa using Step.start j (a x)

theorem WalkLabel.extend (h : WalkLabel A P j ε a x m z)
    (hp : ∀ p ∈ Pr, Nat.Prime p) (hb : ∀ p ∈ Pr, p ≤ P)
    (hm : ∀ i ∈ A.links, D.p i ∈ Pr ∧ D.q i ∈ Pr)
    (hn : ∀ i ∈ A.links, D.p i ≠ D.q i) (hP : 1 ≤ P) (he : 0 ≤ ε)
    (ht : ∀ i ∈ A.links, Step j ε (a (D.src i)) (a (D.dst i)) (D.p i) (D.q i))
    {i : I} (hi : i ∈ admissible D A z) :
    WalkLabel A P j ε a x (m+1) (advance D z i) := by
  obtain ⟨hi,hs,hu,hv⟩ := mem_filter.mp hi
  obtain ⟨hi₁,hi₂⟩ := hm i hi
  have h₁ := hp _ hi₁
  have h₂ := hp _ hi₂
  have hc := (Nat.coprime_primes h₁ h₂).mpr (hn i hi)
  have hc₁ := (Nat.coprime_mul_iff_right.mp hu).2
  have hc₂ := (Nat.coprime_mul_iff_right.mp hv).1.symm
  have hs' := ht i hi
  rw [hs] at hs'
  refine ⟨(A.endpoints i hi).2,Nat.mul_pos h.posU h₁.pos,Nat.mul_pos h.posV h₂.pos,?_,?_,
    (h.reduced.mul_right hc₂).mul_left (hc₁.mul_right hc),
    h.step.extend hs' h.leU (hb _ hi₂) hP he⟩
  · rw [pow_succ]
    exact Nat.mul_le_mul h.leU (hb _ hi₁)
  rw [pow_succ]
  exact Nat.mul_le_mul h.leV (hb _ hi₂)

theorem WalkLabel.cross_ne (h : WalkLabel A P j ε a x m z)
    (h' : WalkLabel A P j ε a x m w) (hn : z ≠ w) (hv : z.1 = w.1) :
    z.2.1*w.2.2 ≠ z.2.2*w.2.1 := by
  intro eq
  have h₁ : z.2.1 ∣ w.2.1 :=
    h.reduced.dvd_of_dvd_mul_left (eq ▸ dvd_mul_right z.2.1 w.2.2)
  have h₂ : w.2.1 ∣ z.2.1 :=
    h'.reduced.dvd_of_dvd_mul_right (eq.symm ▸ dvd_mul_left w.2.1 z.2.2)
  have hU := Nat.dvd_antisymm h₁ h₂
  rw [← hU,Nat.mul_comm z.2.2] at eq
  exact hn (Prod.ext hv (Prod.ext hU (Nat.mul_left_cancel h.posU eq.symm)))

theorem WalkLabel.choices (h : WalkLabel A P j ε a x m z)
    (hp : ∀ p ∈ Pr, Nat.Prime p)
    (hm : ∀ i ∈ A.links, D.p i ∈ Pr ∧ D.q i ∈ Pr)
    (hs : SrcUnique A) (hP : 1 ≤ P) (hmk : m ≤ k)
    (hd : ∀ x ∈ A.verts, L+2*Nat.log 2 ((P^k)^2)*Pr.card ≤
      (A.links.filter fun i => D.src i = x).card) :
    L ≤ (admissible D A z).card := by
  have hm' := Nat.pow_le_pow_right hP hmk
  have hb : z.2.1*z.2.2 ≤ (P^k)^2 := by
    rw [sq]
    exact Nat.mul_le_mul (h.leU.trans hm') (h.leV.trans hm')
  have hl : 2*Nat.log 2 (z.2.1*z.2.2)*Pr.card ≤ 2*Nat.log 2 ((P^k)^2)*Pr.card :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.log_mono_right hb))
  have hv := admissible_card hs hm hp z (Nat.mul_pos h.posU h.posV).ne'
  have hd' := hd z.1 h.mem
  omega

/-- Each admissible continuation contributes one new label. The number
of incoming continuations of a fixed label is bounded by the number of
choices of its two final prime divisors. -/
theorem walk_labels
    (hp : ∀ p ∈ Pr, Nat.Prime p) (hb : ∀ p ∈ Pr, p ≤ P)
    (hm : ∀ i ∈ A.links, D.p i ∈ Pr ∧ D.q i ∈ Pr)
    (hn : ∀ i ∈ A.links, D.p i ≠ D.q i)
    (hs : SrcUnique A) (hu : Replicate.Unique A) (hP : 1 ≤ P) (he : 0 ≤ ε)
    (ht : ∀ i ∈ A.links, Step j ε (a (D.src i)) (a (D.dst i)) (D.p i) (D.q i))
    (hd : ∀ x ∈ A.verts, L+2*Nat.log 2 ((P^k)^2)*Pr.card ≤
      (A.links.filter fun i => D.src i = x).card) (hx : x ∈ A.verts) (hmk : m ≤ k) :
    ∃ W : Finset (Label V), (∀ z ∈ W, WalkLabel A P j ε a x m z) ∧
      L^m ≤ (Nat.log 2 (P^k))^(2*m)*W.card := by
  induction m with
  | zero =>
    refine ⟨{(x,1,1)},?_,by simp⟩
    intro z hz
    rw [mem_singleton.mp hz]
    exact WalkLabel.start hx
  | succ m ih =>
    obtain ⟨W,hw,hc⟩ := ih (Nat.le_of_succ_le hmk)
    have hw' : ∀ z ∈ next A W, WalkLabel A P j ε a x (m+1) z := by
      intro z hz
      obtain ⟨w,hw₁,hw₂⟩ := mem_biUnion.mp hz
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hw₂
      exact (hw _ hw₁).extend hp hb hm hn hP he ht hi
    refine ⟨next A W,hw',?_⟩
    have hl (z) (hz : z ∈ W) : L ≤ (admissible D A z).card :=
      (hw _ hz).choices hp hm hs hP (Nat.le_of_succ_le hmk) hd
    have hb' := Nat.pow_le_pow_right hP hmk
    have hc' := next_card (Z := P^k) hu
      (fun i hi => ⟨hp _ (hm i hi).1,hp _ (hm i hi).2⟩) hl
      (fun z hz => by
        have h := hw' z hz
        exact ⟨h.posU,h.leU.trans hb',h.posV,h.leV.trans hb'⟩)
    calc
      L^(m+1) = L * L^m := by rw [pow_succ,mul_comm]
      _ ≤ L*((Nat.log 2 (P^k))^(2*m)*W.card) := Nat.mul_le_mul_left _ hc
      _ = (Nat.log 2 (P^k))^(2*m)*(L*W.card) := by ring
      _ ≤ (Nat.log 2 (P^k))^(2*m)*((Nat.log 2 (P^k))^2*(next A W).card) :=
        Nat.mul_le_mul_left _ hc'
      _ = _ := by rw [← mul_assoc,← pow_add,Nat.mul_succ]

/-- Two distinct reduced labels over the same endpoint give unequal
cross products, hence a rational approximation at the starting point. -/
theorem walk_approx
    (hp : ∀ p ∈ Pr, Nat.Prime p) (hb : ∀ p ∈ Pr, p ≤ P)
    (hm : ∀ i ∈ A.links, D.p i ∈ Pr ∧ D.q i ∈ Pr)
    (hn : ∀ i ∈ A.links, D.p i ≠ D.q i)
    (hs : SrcUnique A) (hu : Replicate.Unique A) (hP : 1 ≤ P) (hj : 1 ≤ j) (he : 0 ≤ ε)
    (ht : ∀ i ∈ A.links, Step j ε (a (D.src i)) (a (D.dst i)) (D.p i) (D.q i))
    (hd : ∀ x ∈ A.verts, L+2*Nat.log 2 ((P^k)^2)*Pr.card ≤
      (A.links.filter fun i => D.src i = x).card)
    (hl : (Nat.log 2 (P^k))^(2*k)*A.verts.card < L^k) :
    ∀ x ∈ A.verts, ∃ r : ℚ, r.den ≤ (P^k)^(2*j)*2 ∧
      |a x-r| ≤ 2*((P:ℝ)^k)^j*(k*(P:ℝ)^(k*j)*ε) := by
  intro x hx
  obtain ⟨W,hw,hc⟩ := walk_labels hp hb hm hn hs hu hP he ht hd hx le_rfl
  have hlt : A.verts.card < W.card := Nat.lt_of_mul_lt_mul_left (hl.trans_le hc)
  obtain ⟨z,hz,w,hW,hne,heq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (f := Prod.fst) hlt (fun z hz => (hw z hz).mem)
  have h := hw z hz
  have h' := hw w hW
  have hs' := h'.step
  change z.1 = w.1 at heq
  rw [← heq] at hs'
  exact h.step.approx hs' hj (h.cross_ne h' hne heq) h.leU h.leV h'.leU h'.leV

end
end Liouville.Coeff
