import Liouville.PrefixHyperbola
namespace Liouville.Prefix
open Finset ArithmeticFunction Characters Spectrum Mellin Filter Topology
noncomputable section
variable {q N M : ℕ} {v ε : ℝ}

variable (χ : DirichletCharacter ℂ q) (v : ℝ)

def plain (n : ℕ) := χ n * twist n v
def logSum (N : ℕ) := ∑ n ∈ Ioc 0 N, Real.log n • mode χ v n
def conv (f : ℕ → ℂ) (N : ℕ) :=
  ∑ m ∈ Ioc 0 N, mode χ v m * ∑ d ∈ Ioc 0 (N/m), f d
def signed (d : ℕ) := vonMangoldt d • mode χ v d

theorem plain_norm (n : ℕ) : ‖plain χ v n‖ ≤ 1 := by
  rw [plain,norm_mul,twist,Complex.norm_exp]
  simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_im]
  simpa using χ.norm_le_one (n : ZMod q)

theorem plain_mul {m d : ℕ} (hm : 0 < m) (hd : 0 < d) :
    plain χ v (m*d) = plain χ v m * plain χ v d := by
  simp only [plain,twist,Nat.cast_mul,map_mul,
    Real.log_mul (by positivity : (m:ℝ) ≠ 0) (by positivity : (d:ℝ) ≠ 0),Complex.ofReal_add,
    mul_add,Complex.exp_add]
  ring

theorem mode_plain (m : ℕ) : mode χ v m = sign m • plain χ v m := by
  rw [mode,wave,plain,Complex.real_smul]
  ring

theorem plain_conv (N : ℕ) : ‖conv χ v (plain χ v) N‖ ≤ N := by
  simp only [conv,mul_sum]
  rw [hyperbola (fun m d => mode χ v m * plain χ v d)]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (by simp : ∑ _n ∈ Ioc 0 N, (1:ℝ) ≤ N)
  apply sum_le_sum
  intro n hn
  have he : ∑ m ∈ n.divisors, mode χ v m * plain χ v (n/m) =
      (∑ m ∈ n.divisors, sign m) • plain χ v n := by
    rw [sum_smul]
    apply sum_congr rfl
    intro m hm
    have hp := Nat.pos_of_mem_divisors hm
    have hd := (Nat.mem_divisors.mp hm).1
    rw [mode_plain,smul_mul_assoc,← plain_mul χ v hp
      (Nat.div_pos (Nat.le_of_dvd (mem_Ioc.mp hn).1 hd) hp),Nat.mul_div_cancel' hd]
  rw [he,norm_smul,Real.norm_eq_abs]
  exact mul_le_one₀ (divisor_bound n) (norm_nonneg _) (plain_norm χ v n)

theorem signed_conv (N : ℕ) : conv χ v (signed χ v) N = logSum χ v N := by
  simp only [conv,mul_sum]
  rw [exchange (fun m d => mode χ v m * signed χ v d),
    hyperbola (fun d m => mode χ v m * signed χ v d)]
  apply sum_congr rfl
  intro n hn
  rw [← vonMangoldt_sum,sum_smul]
  apply sum_congr rfl
  intro d hd
  have hp := Nat.pos_of_mem_divisors hd
  have ha := (Nat.mem_divisors.mp hd).1
  have hm := Nat.div_pos (Nat.le_of_dvd (mem_Ioc.mp hn).1 ha) hp
  rw [signed,mul_smul_comm]
  congr 1
  conv_rhs => rw [← Nat.div_mul_cancel ha]
  rw [mode,mode,mode,Nat.cast_mul,map_mul,wave_mul v hm hp]
  ring
end
end Liouville.Prefix
