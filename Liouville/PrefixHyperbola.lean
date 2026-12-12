import Liouville.PrefixDivisors
namespace Liouville.Prefix
open Finset ArithmeticFunction Characters Spectrum Mellin Filter Topology
noncomputable section
variable {q N M : ℕ} {v ε : ℝ}

variable {A : Type*} [AddCommMonoid A]

theorem hyperbola (f : ℕ → ℕ → A) (N : ℕ) :
    ∑ m ∈ Ioc 0 N, ∑ d ∈ Ioc 0 (N/m), f m d =
      ∑ n ∈ Ioc 0 N, ∑ m ∈ n.divisors, f m (n/m) := by
  let B := ((Ioc 0 N) ×ˢ (Ioc 0 N)).filter (fun t => t.1*t.2 ≤ N)
  have hb (t : ℕ × ℕ) : t ∈ B ↔ 0 < t.1 ∧ 0 < t.2 ∧ t.1*t.2 ≤ N := by
    simp only [B,mem_filter,mem_product,mem_Ioc]
    exact ⟨fun h => ⟨h.1.1.1,h.1.2.1,h.2⟩,fun h =>
      ⟨⟨⟨h.1,(Nat.le_mul_of_pos_right _ h.2.1).trans h.2.2⟩,
        h.2.1,(Nat.le_mul_of_pos_left _ h.1).trans h.2.2⟩,h.2.2⟩⟩
  have ht (t : ℕ × ℕ) (h : t ∈ B) : t.1*t.2 ∈ Ioc 0 N := by
    obtain ⟨ha,hb,hc⟩ := (hb t).mp h
    exact mem_Ioc.mpr ⟨mul_pos ha hb,hc⟩
  trans ∑ t ∈ B, f t.1 t.2
  · unfold B
    rw [sum_filter,sum_product]
    apply sum_congr rfl
    intro m hm
    have h := (mem_Ioc.mp hm).1
    rw [← sum_filter]
    congr 1
    ext d
    rw [mem_filter,mem_Ioc,mem_Ioc,Nat.le_div_iff_mul_le h,mul_comm d m]
    exact ⟨fun hd => ⟨⟨hd.1,(Nat.le_mul_of_pos_left d h).trans hd.2⟩,hd.2⟩,
      fun hd => ⟨hd.1.1,hd.2⟩⟩
  rw [← sum_fiberwise_of_maps_to ht]
  apply sum_congr rfl
  intro n hn
  have he : B.filter (fun t => t.1*t.2 = n) = n.divisorsAntidiagonal := by
    ext t
    rw [mem_filter,hb,Nat.mem_divisorsAntidiagonal]
    obtain ⟨hp,hl⟩ := mem_Ioc.mp hn
    exact ⟨fun h => ⟨h.2,hp.ne'⟩,fun h =>
      ⟨⟨Nat.pos_of_mul_pos_right (h.1.symm ▸ hp),Nat.pos_of_mul_pos_left (h.1.symm ▸ hp),
        h.1.le.trans hl⟩,h.1⟩⟩
  rw [he,Nat.sum_divisorsAntidiagonal f]

theorem exchange (f : ℕ → ℕ → A) (N : ℕ) :
    ∑ m ∈ Ioc 0 N, ∑ d ∈ Ioc 0 (N/m), f m d =
      ∑ d ∈ Ioc 0 N, ∑ m ∈ Ioc 0 (N/d), f m d := by
  rw [hyperbola,hyperbola (fun d m => f m d)]
  apply sum_congr rfl
  intro n _
  rw [← Nat.sum_divisorsAntidiagonal f,
    ← Nat.sum_divisorsAntidiagonal (fun d m => f m d)]
  nth_rw 1 [← Nat.map_swap_divisorsAntidiagonal]
  rw [sum_map]
  rfl
end
end Liouville.Prefix
