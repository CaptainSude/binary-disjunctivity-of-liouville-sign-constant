import Liouville.PrimeBand
import Liouville.Diagonal
import Liouville.SeedForecast
namespace Liouville
open Filter Topology Residues
noncomputable section

/-- Keep any countable collection of iterated limits while making the product
of the chosen primes negligible relative to the start of the window. -/
theorem schedule {X : ℕ → ℕ} (hx : Tendsto X atTop atTop) (P : ℕ → ℕ)
    (test : ℕ → ℕ → ℕ → ℝ) (limit : ℕ → ℕ → ℝ) (target : ℕ → ℝ)
    (rows : ∀ i r, Tendsto (test i r) atTop (𝓝 (limit i r)))
    (outer : ∀ i, Tendsto (limit i) atTop (𝓝 (target i))) :
    ∃ B : ℕ → ℕ, Tendsto B atTop atTop ∧
      Tendsto (fun n => (B n:ℝ)/((X n:ℝ)+1)) atTop (𝓝 0) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        1/((X n:ℝ)+1) * (P (B n):ℝ) ≤ mass (X n) (X n^2) * ε) ∧
      ∀ i, Tendsto (fun n => test i (B n) n) atTop (𝓝 (target i)) := by
  let f : ℕ → ℕ → ℕ → ℝ
    | 0, r, n => 1/((X n:ℝ)+1) * P r
    | 1, r, n => (r:ℝ)/((X n:ℝ)+1)
    | i+2, r, n => test i r n
  let g : ℕ → ℕ → ℝ
    | 0, _ | 1, _ => 0
    | i+2, r => limit i r
  let h : ℕ → ℝ
    | 0 | 1 => 0
    | i+2 => target i
  have hz := tendsto_one_div_add_atTop_nhds_zero_nat.comp hx
  have hf : ∀ i r, Tendsto (f i r) atTop (𝓝 (g i r)) := by
    rintro (_|_|i) r
    · simpa [f,g,Function.comp_def] using hz.mul_const (P r:ℝ)
    · simpa [f,g,Function.comp_def,← mul_div_assoc] using hz.const_mul (r:ℝ)
    · exact rows i r
  have hg : ∀ i, Tendsto (g i) atTop (𝓝 (h i)) := by
    rintro (_|_|i)
    · exact tendsto_const_nhds
    · exact tendsto_const_nhds
    · exact outer i
  obtain ⟨B,hb,ht⟩ := slow_diagonal f g h hf hg
  refine ⟨B,hb,ht 1,?_,fun i => ht (i+2)⟩
  intro ε he
  filter_upwards [(tendsto_order.mp (ht 0)).2 (ε/2) (by change 0 < ε/2; positivity),
    hx.eventually (eventually_ge_atTop 2)] with n hn hu
  exact hn.le.trans (by linarith [mul_le_mul_of_nonneg_right (harm_lower hu) he.le])

def bandAt (r : ℕ) : Finset ℕ :=
  (prime_band (B := max 2 r) (j := 0) (le_max_left _ _) (by omega)).choose

theorem scheduled_bands {X : ℕ → ℕ} (hx : Tendsto X atTop atTop)
    (test : ℕ → ℕ → ℕ → ℝ) (limit : ℕ → ℕ → ℝ) (target : ℕ → ℝ)
    (rows : ∀ i r, Tendsto (test i r) atTop (𝓝 (limit i r)))
    (outer : ∀ i, Tendsto (limit i) atTop (𝓝 (target i))) :
    ∃ B : ℕ → ℕ, ∃ t : ℕ → Finset ℕ, t = bandAt ∘ B ∧ Tendsto B atTop atTop ∧
      Tendsto (fun n => (B n:ℝ)/((X n:ℝ)+1)) atTop (𝓝 0) ∧
      (∀ n, ∀ p ∈ t n, Nat.Prime p) ∧
      (∀ n, ∀ a b : t n, a ≠ b → Nat.Coprime a.val b.val) ∧
      (∀ j : ℕ, ∀ᶠ n in atTop, BandSize (fun i : t n => i.val) (B n) j) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        1/((X n:ℝ)+1) * ((∏ i : t n, i.val : ℕ):ℝ) ≤ mass (X n) (X n^2) * ε) ∧
      ∀ i, Tendsto (fun n => test i (B n) n) atTop (𝓝 (target i)) := by
  let s := bandAt
  have spec (r : ℕ) : (∀ p ∈ s r, Nat.Prime p) ∧ BandSize (fun i : s r => i.val) (max 2 r) 0 :=
    (prime_band (B := max 2 r) (j := 0) (le_max_left _ _) (by omega)).choose_spec
  have hp (r : ℕ) := (spec r).1
  have hs (r : ℕ) := (spec r).2
  obtain ⟨B,hb,hu,he,ht⟩ := schedule hx (fun r => ∏ i : s r, i.val) test limit target rows outer
  refine ⟨B,fun n => s (B n),rfl,hb,hu,fun n => hp _,?_,?_,he,ht⟩
  · intro n a b h
    exact (Nat.coprime_primes (hp _ _ a.property) (hp _ _ b.property)).mpr
      (fun e => h (Subtype.ext e))
  intro j
  filter_upwards [hb.eventually (eventually_ge_atTop 2),
    hb.eventually (eventually_ge_atTop (4*j))] with n hn hj
  have h := hs (B n)
  rw [max_eq_right hn] at h
  exact ⟨hn,hj,h.large,h.lo,h.hi⟩

end
end Liouville
