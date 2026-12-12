import Liouville.CleanWindows
namespace Liouville.Sliding
open Finset Filter Topology Fit
noncomputable section

def Extraction (F : Set Row) :=
  ∀ (A : Scales) (η δ : ℝ), 0 < η → 0 < δ → ∃ bad : ℕ → ℕ → ℕ → Prop,
    (∀ j, Rare A (bad j)) ∧
    ∀ (φ : ℕ → ℕ) (S : ℕ → Finset ℕ), Tendsto φ atTop atTop →
      (∀ n, Many A F η δ (φ n) (S n)) →
      (∀ n, ∀ x ∈ S n, ∀ j ≤ n, ¬ bad j (φ n) x) →
      ∃ B : Parameters, ∃ᶠ n in atTop, Cluster B (A.X (φ n)) (A.H (φ n))

theorem Extraction.few {F : Set Row} (h : Extraction F) (ht : TwistMean) : Few F := by
  intro A η δ he hd
  obtain ⟨bad,hr,hb⟩ := h A η (δ/2) he (half_pos hd)
  by_contra hf
  rw [not_eventually] at hf
  have hc (N : ℕ) : ∃ n ≥ N, ∃ T, Many A F η (δ/2) n T ∧
      ∀ x ∈ T, ∀ j ≤ N, ¬ bad j n x := by
    obtain ⟨n,hn,hp,hu⟩ := (hf.and_eventually
      ((prune (F := F) (η := η) hr hd N).and (eventually_ge_atTop N))).exists
    push Not at hn
    obtain ⟨S,hs,hh,hl⟩ := hn
    exact ⟨n,hu,hp S ⟨hs,hl,hh⟩⟩
  choose φ hφ S hs using hc
  have hl : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
  obtain ⟨B,hB⟩ := hb φ S hl (fun n => (hs n).1) (fun n => (hs n).2)
  exact hB (hl.eventually (ht.exclude B A))

def Tower (level : ℕ → Set Row → Prop) :=
  (∀ F, level 0 F → ∃ q, 0 < q ∧ PeriodicRows q F) ∧
  ∀ d, (∀ e ≤ d, ∀ G, level e G → Few G) →
    ∀ F, level (d+1) F → Extraction F

theorem Tower.few {level : ℕ → Set Row → Prop} (h : Tower level) (ht : TwistMean)
    (d : ℕ) : ∀ F, level d F → Few F := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro F hf
    cases d with
    | zero =>
      obtain ⟨q,hq,hp⟩ := h.1 F hf
      exact ht.periodic hq hp
    | succ d =>
      exact (h.2 d (fun e he => ih e (Nat.lt_succ_of_le he)) F hf).few ht

end
end Liouville.Sliding
