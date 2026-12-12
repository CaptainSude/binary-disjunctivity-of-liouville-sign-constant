import Liouville.CharacterScale
namespace Liouville.Characters
open Finset Filter Topology Sliding Spectrum
noncomputable section
variable {q d r : ℕ}

def UnitMean := ∀ q r : ℕ, 0 < q → r.Coprime q → Mean (select q r)

theorem UnitMean.all (h : UnitMean) (hq : 0 < q) (r : ℕ) : Mean (select q r) := by
  have hd := Nat.gcd_pos_of_pos_right r hq
  have hu : 0 < q / r.gcd q := Nat.div_pos (Nat.le_of_dvd hq (Nat.gcd_dvd_right r q)) hd
  have ht := (h _ _ hu (Nat.coprime_div_gcd_div_gcd hd)).inflate hd
  rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_right r q),Nat.mul_div_cancel' (Nat.gcd_dvd_left r q)] at ht

theorem UnitMean.dyadic (h : UnitMean) : DyadicMean := by
  intro A q D hq ε he
  have hu : ∀ᶠ n in atTop, ∀ i : Fin q, ∀ v : ℝ, |v| ≤ (A.X n:ℝ)^D →
      total (select q i.val v) (A.X n) (A.H n) ≤ ε*A.X n*A.H n :=
    eventually_all.mpr fun i => h.all hq i.val A D ε he
  filter_upwards [hu] with n hn
  intro p hp
  exact (sum_le_sum fun t _ => project_block p (A.H n) t).trans
    (hn p.residue p.freq hp)

end
end Liouville.Characters
