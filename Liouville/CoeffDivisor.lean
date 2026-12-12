import Liouville.LocalTower

namespace Liouville.Coeff

/-- Any integer exceeding N! has a prime-power divisor above N.
Unless the divisor is prime it can be chosen at most N². -/
theorem divisor_explicit {N d : ℕ} (hd : N.factorial < d) :
    ∃ p k : ℕ, Nat.Prime p ∧ 0 < k ∧ p^k ∣ d ∧ N < p^k ∧ (k = 1 ∨ p^k ≤ N*N) := by
  have h : ¬ d ∣ N.factorial := fun he => hd.not_ge (Nat.le_of_dvd (Nat.factorial_pos N) he)
  rw [Nat.dvd_iff_prime_pow_dvd_dvd] at h
  push Not at h
  obtain ⟨p,k,hp,hk,hn⟩ := h
  have hk' : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  by_cases hl : N < p
  · exact ⟨p,1,hp,one_pos,(pow_dvd_pow p hk').trans hk,by simpa,Or.inl rfl⟩
  have hp' := le_of_not_gt hl
  have hb : N < p^k := lt_of_not_ge (fun hb => hn (Nat.dvd_factorial (pow_pos hp.pos _) hb))
  have hx : ∃ j : ℕ, N < p^j := ⟨k,hb⟩
  have hy := Nat.find_spec hx
  have hz := (pow_dvd_pow p (Nat.find_min' hx hb)).trans hk
  have ht : 0 < Nat.find hx := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,pow_zero] at hy
    exact hy.not_ge (hp.pos.trans_le hp')
  refine ⟨p,Nat.find hx,hp,ht,hz,hy,Or.inr ?_⟩
  have hm := le_of_not_gt (Nat.find_min hx (Nat.sub_lt ht one_pos))
  calc
    p^Nat.find hx = p^(Nat.find hx-1)*p := by rw [← pow_succ,Nat.sub_add_cancel ht]
    _ ≤ N*N := Nat.mul_le_mul hm hp'

theorem divisor (N : ℕ) : ∃ C D : ℕ, ∀ d : ℕ, D < d →
    ∃ e : ℕ, e ∣ d ∧ N < e ∧ (Nat.Prime e ∨ e ≤ C) ∧
      ∃ p k : ℕ, Nat.Prime p ∧ e = p^k := by
  refine ⟨N*N,N.factorial,fun d hd => ?_⟩
  obtain ⟨p,k,hp,_,he,hl,hk⟩ := divisor_explicit hd
  exact ⟨p^k,he,hl,hk.imp_left (fun h => by rwa [h,pow_one]),p,k,hp,rfl⟩

end Liouville.Coeff
