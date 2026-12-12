import Liouville.Condition
namespace Liouville.Residues
open Filter Topology
noncomputable section

variable {ι : Type} {a : ℝ} {X : ℕ → ℕ}

def observe (a : ℝ) (x : ℕ) (f : ℕ → ℝ) : Option ℕ → ℝ
  | none => meanOn x f
  | some j => conditional a j x f

theorem observe_bound {x : ℕ} (hx : 2 ≤ x) {f : ℕ → ℝ}
    (hf : ∀ t, |f t| ≤ 1) (j : Option ℕ) : |observe a x f j| ≤ 1 := by
  cases j with
  | some j => exact conditional_bound hx hf
  | none =>
    have hp : 0 < mass x (x^2) := by linarith [harm_lower hx]
    exact (mean_abs hp f).trans ((mean_mono hp (fun t _ => hf t)).trans_eq (mean_const hp 1))

theorem extract_observations [Countable ι] (a : ℝ) (hx : Tendsto X atTop atTop)
    (f : ι → ℕ → ℕ → ℝ) (hf : ∀ i n t, |f i n t| ≤ 1) :
    ∃ (φ : ℕ → ℕ) (L : ι → Option ℕ → ℝ), StrictMono φ ∧ (∀ n, 2 ≤ X (φ n)) ∧
      (∀ i j, |L i j| ≤ 1) ∧ ∀ i j,
      Tendsto (fun n => observe a (X (φ n)) (f i (φ n)) j) atTop (𝓝 (L i j)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hx.eventually (eventually_ge_atTop 2))
  let F (n : ℕ) (u : ι × Option ℕ) := observe a (X (n+N)) (f u.1 (n+N)) u.2
  have hb (n : ℕ) : F n ∈ Set.Icc (fun _ => (-1:ℝ)) (fun _ => 1) := by
    have he (u : ι × Option ℕ) : -1 ≤ F n u ∧ F n u ≤ 1 :=
      abs_le.mp (observe_bound (hN _ (by omega)) (hf _ _) _)
    exact ⟨fun u => (he u).1,fun u => (he u).2⟩
  obtain ⟨p,hp,φ,hφ,ht⟩ := isCompact_Icc.tendsto_subseq hb
  exact ⟨fun n => φ n + N,fun i j => p (i,j),fun _ _ h => Nat.add_lt_add_right (hφ h) N,
    fun n => hN (φ n+N) (by omega),fun i j => abs_le.mpr ⟨hp.1 (i,j),hp.2 (i,j)⟩,
    fun i j => tendsto_pi_nhds.mp ht (i,j)⟩

theorem relative_period (hu : 8*a < 1) (hx : Tendsto X atTop atTop) :
    Tendsto (fun n => 1/((X n:ℝ)+1)*(bandProduct (radius a (X n)):ℝ) /
      mass (X n) (X n^2)) atTop (𝓝 0) := by
  have ht := ((band_period hu).comp hx).const_mul 2
  rw [mul_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · filter_upwards [hx.eventually (eventually_ge_atTop 2)] with n hn
    exact div_nonneg (by positivity) (by linarith [harm_lower hn])
  filter_upwards [hx.eventually (eventually_ge_atTop 2)] with n hn
  have hm := harm_lower hn
  rw [div_le_iff₀ (by linarith : 0 < mass (X n) (X n^2))]
  simp only [Function.comp_apply]
  nlinarith [mul_nonneg (by positivity : 0 ≤ 1/((X n:ℝ)+1)*(bandProduct (radius a (X n)):ℝ))
    (sub_nonneg.mpr hm)]

theorem band_coprime (r : ℝ) (i j : logBand r) (h : i ≠ j) :
    Nat.Coprime (bandPrimes r i) (bandPrimes r j) :=
  (Nat.coprime_primes (logBand_mem.mp i.property).1 (logBand_mem.mp j.property).1).mpr
    (fun e => h (Subtype.ext e))

theorem extract_signs [Countable ι] (hm : MertensInput) (ha : 0 < a) (hu : 8*a < 1)
    (hx : Tendsto X atTop atTop) (g : ι → ℕ → ℕ → ℝ) (hg : ∀ i n t, |g i n t| ≤ 1) :
    ∃ (φ : ℕ → ℕ) (L : ι → Option ℕ → ℝ), StrictMono φ ∧ (∀ i j, |L i j| ≤ 1) ∧
      (∀ i, Tendsto (fun n => meanOn (X (φ n)) (fun t => sign t * g i (φ n) t)) atTop
        (𝓝 (L i none))) ∧
      (∀ i j, Tendsto (fun n => sliceValue a j (X (φ n)) (g i (φ n))) atTop (𝓝 (L i (some j)))) ∧
      ∀ i b, (∀ j, b ≤ L i (some j)) → b ≤ L i none := by
  let f := fun i n t => sign t * g i n t
  have hf (i n t) : |f i n t| ≤ 1 := by
    unfold f
    rw [abs_mul,sign_abs,one_mul]
    exact hg i n t
  obtain ⟨φ,L,hφ,hX,hb,ht⟩ := extract_observations a hx f hf
  have hx' := hx.comp hφ.tendsto_atTop
  refine ⟨φ,L,hφ,hb,fun i => ht i none,fun i j =>
    (slice_conditional hm ha hu hx').mpr (ht i (some j)),?_⟩
  intro i b h
  let R : Representative (L i none) (fun j => L i (some j)) :=
    { F := logFamily hm ha hx'
      X := X ∘ φ
      Y := fun n => X (φ n)^2
      positive := fun n => by simp only [Function.comp_apply]; linarith [harm_lower (hX n)]
      coprime := fun n => band_coprime _
      negligible := relative_period hu hx'
      v := g i ∘ φ
      bounded := fun n => hg i (φ n)
      ordinary := ht i none
      slice := fun j => (conditional_iff hm ha hu hx' (g := f i ∘ φ) (j := j)).mp (ht i (some j)) }
  exact R.lower h

end
end Liouville.Residues
