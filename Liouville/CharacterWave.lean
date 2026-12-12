import Liouville.ExplicitBridge
namespace Liouville.Characters
open Finset Filter Topology Sliding Spectrum
noncomputable section
variable {q d r : ℕ}

def wave (v : ℝ) (n : ℕ) := (sign n : ℂ)*twist n v
def select (q r : ℕ) (v : ℝ) (n : ℕ) := if n ≡ r [MOD q] then wave v n else 0
def block (f : ℕ → ℂ) (H t : ℕ) := ∑ n ∈ Ioc t (t+H), f n

theorem wave_norm (v : ℝ) (n : ℕ) : ‖wave v n‖ = 1 := by
  rw [wave,norm_mul,Complex.norm_real,Real.norm_eq_abs,Residues.sign_abs,one_mul,twist,
    Complex.norm_exp]
  simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_im]
  simp

theorem wave_mul (v : ℝ) {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    wave v (m*n) = wave v m * wave v n := by
  simp only [wave,sign,omega_mul hm.ne' hn.ne',pow_add,Complex.ofReal_mul,twist,Nat.cast_mul,
    Real.log_mul (by positivity : (m:ℝ) ≠ 0) (by positivity : (n:ℝ) ≠ 0),Complex.ofReal_add,
    mul_add,Complex.exp_add]
  ring

theorem project (p : Tone q) (n : ℕ) :
    p.twisted n = (Complex.exp (p.phase*Complex.I) * select q p.residue.val p.freq n).re := by
  rw [Tone.twisted,Tone.value,select]
  by_cases h : n ≡ p.residue.val [MOD q]
  · rw [if_pos h,if_pos (show n%q = p.residue.val by
      simpa [Nat.ModEq,Nat.mod_eq_of_lt p.residue.isLt] using h)]
    rw [wave,mul_left_comm,twist,← Complex.exp_add,← Complex.exp_ofReal_mul_I_re]
    rw [show (p.phase:ℂ)*Complex.I + Complex.I*p.freq*(Real.log n:ℂ) =
      ((p.freq*Real.log n+p.phase:ℝ):ℂ)*Complex.I by push_cast; ring]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have hh : n%q ≠ p.residue.val := by simpa [Nat.ModEq,Nat.mod_eq_of_lt p.residue.isLt] using h
  simp [hh,h]

theorem project_block (p : Tone q) (H t : ℕ) :
    |raw p.twisted H t| ≤ ‖block (select q p.residue.val p.freq) H t‖ := by
  have he : raw p.twisted H t = ∑ n ∈ Ioc t (t+H), p.twisted n := by
    rw [raw,show Ioc t (t+H) = Ico (t+1) (t+H+1) by ext; simp; omega,sum_Ico_eq_sum_range]
    rw [show t+H+1-(t+1) = H by omega]
  rw [he]
  have hs := Complex.abs_re_le_norm (Complex.exp (p.phase*Complex.I) *
    block (select q p.residue.val p.freq) H t)
  rw [norm_mul,Complex.norm_exp,show ((p.phase:ℂ)*Complex.I).re = 0 by simp] at hs
  simpa only [block,mul_sum,Complex.re_sum,← project,mul_zero,zero_mul,sub_zero,
    Real.exp_zero,one_mul] using hs

end
end Liouville.Characters
