import Liouville.LaunchBase
namespace Liouville.Launch
open Finset Filter Topology Sliding Fit Tower Collision NilCatalog
noncomputable section
open scoped Classical
variable {I G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
  {M : Model P Γ} {U : Scales} {φ : ℕ → ℕ} {F : Set Row}
  {X H i q d j k : ℕ} {S Q : Finset ℕ} {p η δ : ℝ}

/-- Removing a bounded periodic mask costs at most its period if one
restricts to a suitable residue class. -/
theorem mask_hit (hq : 0 < q) {A : Finset ℕ} {f p : ℕ → ℝ} {T : ℝ}
    (hp : ∀ r, |p r| ≤ 1) (hs : T < |∑ n ∈ A, p (n%q)*f n|) :
    ∃ r < q, T/q < |∑ n ∈ A, if n%q = r then f n else 0| := by
  let b := fun r => ∑ n ∈ A, if n%q = r then f n else 0
  have he : (∑ n ∈ A, p (n%q)*f n) = ∑ r ∈ range q, p r * b r := by
    simp only [b,mul_sum,mul_ite,mul_zero]
    rw [sum_comm (s := range q)]
    apply sum_congr rfl
    intro n _
    simp [Nat.mod_lt n hq]
  rw [he] at hs
  by_contra! ha
  apply hs.not_ge
  calc
    _ ≤ ∑ r ∈ range q, |p r*b r| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ range q, T/(q:ℝ) := by
      apply sum_le_sum
      intro r hr
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hp r)).trans (ha r (mem_range.mp hr))
    _ = T := by
      rw [sum_const,card_range,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity)]

omit [Group G] in
theorem selected_hit (D : Sieve.Packet S η) (hq : 0 < q) (w : ℕ → Phase G)
    (hw : ∀ x ∈ S, reads q x (w x) (D.row x)) (a : Pair) (ha : a ∈ D.selected) :
    ∃ r < q, hit D.H q sign η w a r := by
  obtain ⟨hx,hc⟩ := mem_product.mp (mem_filter.mp ha).1
  obtain ⟨p,hp,he⟩ := hw _ hx
  have hpos := (D.primes a.2 (mem_biUnion.mpr ⟨D.chosen,D.chosen_mem,hc⟩)).pos
  apply mask_hit (p := fun r => p ((a.2*r)%q))
    (f := fun n => sign n * (w a.1).row (a.2*n)) hq (fun _ => hp _)
  apply (D.selected_corr ha).trans_eq
  apply congrArg abs
  apply sum_congr rfl
  intro n hn
  have hle : a.1+1 ≤ a.2*n := by
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul hpos).mp (mem_Ioc.mp hn).1
  have hmod : (a.2*(n%q))%q = (a.2*n)%q := by
    rw [Nat.mul_mod,Nat.mod_mod,← Nat.mul_mod]
  rw [he,Nat.add_sub_of_le hle,hmod,mul_left_comm]

theorem selected_strong (D : Sieve.Packet S η) (hq : 0 < q) (w : ℕ → Phase G)
    (hw : ∀ x ∈ S, reads q x (w x) (D.row x)) {x : ℕ} (hx : x ∈ S)
    {F : C(Abelian.Torus M.h, ℝ)}
    (hf : ∀ n, (w x).row n = F (Abelian.angles (Tile.radians M (w x).path n))) :
    Tile.strong M (w x).path F (η/2) x D.H hq := by
  obtain ⟨p,hp,he⟩ := hw x hx
  refine ⟨fun r => p r.val,fun _ => hp _,?_⟩
  have h : η/2*D.H < η*D.H := mul_lt_mul_of_pos_right (half_lt_self D.threshold)
    (Nat.cast_pos.mpr D.pos)
  apply (h.trans_le (D.corr x hx)).trans_eq
  apply congrArg abs
  apply congrArg (localSum D.H x)
  funext i
  rw [he,hf]
  rfl

end
end Liouville.Launch
