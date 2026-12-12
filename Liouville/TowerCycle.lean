import Liouville.TowerMixed
namespace Liouville.Tower
open Finset LocalSieve
noncomputable section
variable {G : Type} [Group G] {Γ : Subgroup G} {a b M r : ℕ} {g h : ℝ → G}

theorem repeat_power (a : ℕ) {d : ℕ} (hd : 0 < d) :
    ∃ i j : ℕ, ∀ n : ℤ, (d:ℤ) ∣ (a:ℤ)^i * (n-a*((a:ℤ)^j*n)) := by
  letI : NeZero d := ⟨hd.ne'⟩
  obtain ⟨i,k,hik,he⟩ : ∃ i k : ℕ, i < k ∧ (a:ZMod d)^i = (a:ZMod d)^k := by
    obtain ⟨i,k,hik,he⟩ := Finite.exists_ne_map_eq_of_infinite (fun i : ℕ => (a:ZMod d)^i)
    rcases lt_or_gt_of_ne hik with h|h
    · exact ⟨i,k,h,he⟩
    exact ⟨k,i,h,he.symm⟩
  let j := k-i-1
  rw [show k = i+(j+1) by unfold j; omega,pow_add,pow_succ] at he
  refine ⟨i,j,fun n => ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  linear_combination (n : ZMod d) * he

theorem simultaneously {l : ℕ} (p : Fin l → Form) (a : ℕ)
    (hz : ∀ i n, Whole (sample (p i) n 0))
    (ha : ∀ i n k, Whole (sample (p i) (a*n) k)) :
    ∃ e : ℕ, ∀ i n, Whole (sample (p i) n ((a:ℤ)^e)) := by
  choose d hd hu using fun i => mixed (p i)
  obtain ⟨e,j,he⟩ := repeat_power a (prod_pos (s:=univ) (fun i _ => hd i))
  refine ⟨e,fun i n => ?_⟩
  let t := (a:ℤ)^j*n
  have hdiv : (d i:ℤ) ∣ (∏ i, d i : ℕ) := by exact_mod_cast dvd_prod_of_mem d (mem_univ i)
  have h := hu i (a*t) n (a^e) (hdiv.trans (he n))
  have h' := ((h.plus (hz i n)).plus (ha i t (a^e))).plus ((hz i (a*t)).times (-1))
  push_cast at h'
  convert h' using 1
  ring
end
end Liouville.Tower
