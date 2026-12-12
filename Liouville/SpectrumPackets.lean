import Liouville.SpectrumGrowth
namespace Liouville.Spectrum
open Filter Sliding Sieve Finset Fit Topology
noncomputable section

variable {F : Set Row} {A : Scales} {φ : ℕ → ℕ} {S : ℕ → Finset ℕ} {η : ℝ}

def Selected (F : Set Row) (S : Finset ℕ) (η : ℝ) (X H : ℕ) (a b P : ℝ) (Q : Finset ℕ) :=
  (H:ℝ)^a < 2*P ∧ (∀ p : ℕ, p ∈ Q ↔ Nat.Prime p ∧ P ≤ p ∧ (p:ℝ) < 2*P) ∧
  (∀ p ∈ Q, (H:ℝ)^a < p ∧ (p:ℝ) ≤ (H:ℝ)^b) ∧
  ∃ D : Packet S η, D.X = X ∧ D.H = H ∧ D.chosen = Q ∧ ∀ x ∈ S, D.row x ∈ F

theorem selected {X H : ℕ} {a b : ℝ} {U : Finset ℕ} (h : WholeSeed F U η X H a b) :
    ∃ P Q, Selected F U η X H a b P Q := by
  obtain ⟨D,hx,hh,_,⟨j,hj⟩,hf,hp,_⟩ := h
  have hb (p : ℕ) : p ∈ D.chosen ↔ Nat.Prime p ∧ (2:ℝ)^j ≤ p ∧ (p:ℝ) < 2*2^j := by
    rw [hj,pow_succ,mul_comm (2^j)]
    norm_cast
  refine ⟨2^j,D.chosen,?_,hb,hp,D,hx,hh,rfl,hf⟩
  have he := D.threshold
  have hs : 0 < (D.selected.card:ℝ) := lt_of_le_of_lt (by positivity) D.selected_size
  obtain ⟨⟨x,p⟩,hu⟩ := card_pos.mp (show 0 < D.selected.card by exact_mod_cast hs)
  have hq : p ∈ D.chosen := (mem_product.mp (mem_filter.mp hu).1).2
  exact (hp p hq).1.trans ((hb p).mp hq).2.2

def Ready (F : Set Row) (A : Scales) (φ : ℕ → ℕ) (S : ℕ → Finset ℕ) (η : ℝ) :=
  ∀ b : ℝ, 0 < b → b ≤ 1 → ∃ (a : ℝ) (P : ℕ → ℝ) (Q : ℕ → Finset ℕ),
    0 < a ∧ a < b ∧ (∀ᶠ i in atTop, Selected F (S i) η (A.X (φ i)) (A.H (φ i)) a b (P i) (Q i)) ∧
    ∀ Y : ℕ → ℝ, (∀ᶠ i in atTop, 1 ≤ Y i ∧ Y i ≤ A.X (φ i)) → Bands Y P Q

theorem ready (ht : Tendsto φ atTop atTop) (h : WholeSeeded F A φ S η) :
    Ready F A φ S η := by
  intro b hb hb'
  obtain ⟨a,ha,hl,he⟩ := h b hb hb'
  have hu (i : ℕ) (hi : WholeSeed F (S i) η (A.X (φ i)) (A.H (φ i)) a b) := selected hi
  choose! P Q hs using hu
  have hp := he.mono hs
  exact ⟨a,P,Q,ha,hl,hp,fun _ hy => growth ht ha hy (hp.mono fun _ hi => hi.1)
    (hp.mono fun _ hi => hi.2.1)⟩

end
end Liouville.Spectrum
