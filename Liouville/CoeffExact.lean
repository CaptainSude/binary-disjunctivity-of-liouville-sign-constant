import Liouville.LocalTower

namespace Liouville.Coeff
noncomputable section
variable {D p q j : ℕ} {a b P Z E ε : ℝ} {r s : ℚ} {n : ℤ}

/-- Distance at most ε from the denominator-D lattice, after scaling by D. -/
def Near (D : ℕ) (ε x : ℝ) := ∃ n : ℤ, |(D:ℝ)*x-n| ≤ D*ε

theorem near_one : Near 1 ε a ↔ ∃ n : ℤ, |a-n| ≤ ε := by simp [Near]

theorem Near.scale (h : Near D ε a) : Near 1 (D*ε) (D*a) :=
  near_one.mpr h

theorem Near.mono (h : Near D ε a) (he : ε ≤ E) : Near D E a := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n,hn.trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))⟩

theorem approximant_edge (ha : |a-(r:ℝ)| ≤ E) (hb : |b-(s:ℝ)| ≤ E)
    (hp : (p:ℝ) ≤ P) (hq : (q:ℝ) ≤ P)
    (h : Near 1 ε ((q:ℝ)^j*a-(p:ℝ)^j*b)) :
    Near 1 (ε+2*P^j*E) ((q:ℝ)^j*r-(p:ℝ)^j*s) := by
  obtain ⟨n,hn⟩ := near_one.mp h
  have ha' : |(q:ℝ)^j*(a-r)| ≤ P^j*E := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (q:ℝ)^j)]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hq _) ha (abs_nonneg _)
      (pow_nonneg ((Nat.cast_nonneg _).trans hq) _)
  have hb' : |(p:ℝ)^j*(b-s)| ≤ P^j*E := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (p:ℝ)^j)]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hp _) hb (abs_nonneg _)
      (pow_nonneg ((Nat.cast_nonneg _).trans hp) _)
  obtain ⟨hl,hu⟩ := abs_le.mp hn
  obtain ⟨hl',hu'⟩ := abs_le.mp ha'
  obtain ⟨hl'',hu''⟩ := abs_le.mp hb'
  exact near_one.mpr ⟨n,abs_le.mpr ⟨by linarith only [hl,hu',hl''],
    by linarith only [hu,hl',hu'']⟩⟩

/-- Clearing the two reduced denominators gives an integer residual. -/
theorem clear_edge (r s : ℚ) (p q j : ℕ) (n : ℤ) :
    ((q:ℚ)^j*r - (p:ℚ)^j*s - n)*(r.den*s.den:ℚ) =
      (((q:ℤ)^j*r.num*s.den - (p:ℤ)^j*s.num*r.den - n*(r.den*s.den:ℤ) : ℤ) : ℚ) := by
  push_cast
  rw [← r.mul_den_eq_num,← s.mul_den_eq_num]
  ring

theorem rational_edge (hr : (r.den:ℝ) ≤ Z) (hs : (s.den:ℝ) ≤ Z)
    (h : Near 1 ε ((q:ℝ)^j*r - (p:ℝ)^j*s)) (small : ε*Z^2 < 1) :
    ∃ n : ℤ, (q:ℚ)^j*r - (p:ℚ)^j*s = n := by
  obtain ⟨n,hn⟩ := near_one.mp h
  let z := (q:ℤ)^j*r.num*s.den - (p:ℤ)^j*s.num*r.den - n*(r.den*s.den:ℤ)
  have hc : ((q:ℚ)^j*r - (p:ℚ)^j*s - n)*(r.den*s.den:ℚ) = z :=
    clear_edge r s p q j n
  have hh := congrArg (fun x : ℚ => (x:ℝ)) hc
  dsimp only at hh
  push_cast at hh
  have hm : (r.den:ℝ)*s.den ≤ Z^2 := by
    rw [sq]
    exact mul_le_mul hr hs (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hr)
  have hz : |(z:ℝ)| < 1 := by
    rw [← hh,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (r.den:ℝ)*s.den)]
    exact (mul_le_mul hn hm (by positivity) ((abs_nonneg _).trans hn)).trans_lt small
  have hz' : |z| < 1 := by exact_mod_cast hz
  rw [abs_lt] at hz'
  have he : z = 0 := by omega
  rw [he,Int.cast_zero] at hc
  have hd : (r.den:ℚ)*s.den ≠ 0 := by
    have := r.den_pos
    have := s.den_pos
    positivity
  exact ⟨n,sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_right hd)⟩

theorem exact_edge (ha : |a-(r:ℝ)| ≤ E) (hb : |b-(s:ℝ)| ≤ E)
    (hr : (r.den:ℝ) ≤ Z) (hs : (s.den:ℝ) ≤ Z)
    (hp : (p:ℝ) ≤ P) (hq : (q:ℝ) ≤ P)
    (h : Near 1 ε ((q:ℝ)^j*a-(p:ℝ)^j*b))
    (small : (ε + 2*P^j*E)*Z^2 < 1) :
    ∃ n : ℤ, (q:ℚ)^j*r - (p:ℚ)^j*s = n :=
  rational_edge hr hs (approximant_edge ha hb hp hq h) small

theorem den_dvd_edge (h : (q:ℚ)^j*r-(p:ℚ)^j*s = n) (hq : q.Coprime r.den) :
    r.den ∣ s.den := by
  have hz := clear_edge r s p q j n
  rw [h,sub_self,zero_mul] at hz
  have hz' : (q:ℤ)^j*r.num*s.den - (p:ℤ)^j*s.num*r.den - n*(r.den*s.den:ℤ) = 0 := by
    exact_mod_cast hz.symm
  have hd : (r.den:ℤ) ∣ (q:ℤ)^j*r.num*s.den := by
    refine ⟨(p:ℤ)^j*s.num+n*s.den,?_⟩
    linarith
  have hd' := Int.natAbs_dvd_natAbs.mpr hd
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at hd'
  exact ((hq.pow_left j).mul_left r.reduced).symm.dvd_of_dvd_mul_left hd'

theorem mod_edge (h : (q:ℚ)^j*r-(p:ℚ)^j*s = n) (hd : r.den = s.den)
    (e : ℕ) (he : e ∣ r.den) :
    (q:ZMod e)^j*r.num = (p:ZMod e)^j*s.num := by
  have hz := congrArg (fun x : ℚ => x*(r.den:ℚ)) h
  dsimp only at hz
  rw [sub_mul,mul_assoc,mul_assoc,r.mul_den_eq_num,hd,s.mul_den_eq_num,← hd] at hz
  have hz' : (q:ℤ)^j*r.num-(p:ℤ)^j*s.num = n*r.den := by exact_mod_cast hz
  have hm := congrArg (fun x : ℤ => (x:ZMod e)) hz'
  dsimp only at hm
  push_cast at hm
  rw [(ZMod.natCast_eq_zero_iff _ _).mpr he,mul_zero] at hm
  exact sub_eq_zero.mp hm

theorem den_edge (h : ∃ n : ℤ, (q:ℚ)^j*r-(p:ℚ)^j*s = n)
    (hq : q.Coprime r.den) (hp : p.Coprime s.den) :
    r.den = s.den ∧ ∀ e : ℕ, e ∣ r.den → (q:ZMod e)^j*r.num = (p:ZMod e)^j*s.num := by
  obtain ⟨n,hn⟩ := h
  have hn' : (p:ℚ)^j*s-(q:ℚ)^j*r = ((-n:ℤ):ℚ) := by
    rw [Int.cast_neg,← hn,neg_sub]
  have hd := Nat.dvd_antisymm (den_dvd_edge hn hq) (den_dvd_edge hn' hp)
  exact ⟨hd,mod_edge hn hd⟩
end
end Liouville.Coeff
