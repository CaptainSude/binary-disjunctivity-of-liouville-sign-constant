import Liouville.TwistSparse
namespace Liouville.Sliding
open Finset Filter Topology Fit
noncomputable section

def TwistMean : Prop :=
  ∀ (A : Scales) (q D k : ℕ), 0 < q → 0 < k → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in atTop, ∀ p : Tone q, p.allowed (A.X n) D →
      ∑ t ∈ Ico (A.X n) (3*A.X n), |raw p.twisted (A.H n/k) t| ≤
        ε*A.X n*((A.H n/k:ℕ):ℝ)

structure Parameters where
  q : ℕ
  L : ℕ
  D : ℕ
  C : ℝ
  η : ℝ
  δ : ℝ
  modulus : 0 < q
  count : 0 < L
  cost : 0 < C
  threshold : 0 < η
  density : 0 < δ

def Cluster (B : Parameters) (X H : ℕ) :=
  ∃ (P : Fin B.L → Tone B.q) (S : Finset ℕ),
    (∀ j, (P j).allowed X B.D) ∧ Spaced X H S ∧ B.δ*X < (S.card:ℝ)*H ∧
    ∀ x ∈ S, Resonance P H x B.C B.η

theorem TwistMean.exclude (h : TwistMean) (B : Parameters) (A : Scales) :
    ∀ᶠ n in atTop, ¬ Cluster B (A.X n) (A.H n) := by
  have he := B.threshold
  have hd := B.density
  have hc := B.cost
  have hl := B.count
  obtain ⟨k,hk⟩ := exists_nat_gt (8*B.C*B.L/B.η)
  have hp : 0 < k := Nat.cast_pos (α := ℝ) |>.mp (lt_trans (by positivity) hk)
  let ε := B.η*B.δ/4/(B.C*B.L)
  have hb : B.C*B.L*ε ≤ B.η*B.δ/4 := by
    unfold ε
    rw [mul_div_cancel₀ _ (by positivity)]
  filter_upwards [h A B.q B.D k B.modulus hp ε (by unfold ε; positivity),
    A.eventually_le,A.long.eventually (eventually_ge_atTop k)] with n ht hh hn
  rintro ⟨P,S,hw,hs,hu,hr⟩
  exact hu.not_ge (sparse_modes hs hh hc he ((div_lt_iff₀ he).mp hk).le
    (Nat.div_pos hn hp) hr hb (fun j => ht _ (hw j)))

end
end Liouville.Sliding
