import Liouville.ReturnSliding
namespace Liouville.Sliding
open Filter Topology Finset
noncomputable section

def peak (O : OrbitClass) (B n : ℕ) :=
  sSup (insert (0:ℝ) ((fun f : ℕ → ℝ =>
    |(∑ i : Fin B, sign (n+i.val)*f i.val) / (B:ℝ)|) '' O.family))

theorem peak_spec (O : OrbitClass) (B : ℕ) :
    (∀ n, 0 ≤ peak O B n) ∧ Majorant O B (peak O B) := by
  let A (n : ℕ) := insert (0:ℝ) ((fun f : ℕ → ℝ =>
    |(∑ i : Fin B, sign (n+i.val)*f i.val) / (B:ℝ)|) '' O.family)
  have hu (n) : BddAbove (A n) := by
    refine ⟨1,?_⟩
    rintro _ (rfl|⟨f,hf,rfl⟩)
    · norm_num
    by_cases hb : B = 0
    · simp [hb]
    dsimp only
    rw [abs_div,abs_of_pos (by positivity : 0 < (B:ℝ)),div_le_iff₀ (by positivity : 0 < (B:ℝ))]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    simpa [abs_mul,Residues.sign_abs] using sum_le_sum (s := univ)
      (fun (i : Fin B) _ => O.bounded _ hf i.val)
  exact ⟨fun n => le_csSup (hu n) (Set.mem_insert _ _),
    fun n f hf => le_csSup (hu n) (Set.mem_insert_of_mem _ ⟨f,hf,rfl⟩)⟩

def ordinary (O : OrbitClass) (B z : ℕ) :=
  (∑ i ∈ Ico z (z+z), peak O B (i+1)) / z

def ShortIntervals (O : OrbitClass) :=
  ∀ Y B : ℕ → ℕ, Tendsto Y atTop atTop → Tendsto B atTop atTop →
    Tendsto (fun i => Real.log (B i) / Real.log (Y i)) atTop (𝓝 0) →
    Tendsto (fun i => Real.log (Real.log (Y i)) / Real.log (B i)) atTop (𝓝 0) →
    Tendsto (fun i => ordinary O (B i) (Y i)) atTop (𝓝 0)

def Room (k B z : ℕ) :=
  k ≤ z ∧ k ≤ B ∧ |Real.log B / Real.log z| ≤ 1/((k:ℝ)+1) ∧
    |Real.log (Real.log z) / Real.log B| ≤ 1/((k:ℝ)+1)

theorem ShortIntervals.uniform {O : OrbitClass} (h : ShortIntervals O) {e : ℝ} (he : 0 < e) :
    ∃ k, ∀ B z, Room k B z → ordinary O B z ≤ e := by
  by_contra! hn
  choose B Y hr hl using hn
  have ht {f : ℕ → ℝ} (hf : ∀ k, |f k| ≤ 1/((k:ℝ)+1)) : Tendsto f atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le
      (show Tendsto (fun k : ℕ => -(1/((k:ℝ)+1))) atTop (𝓝 0) by
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat.neg)
      tendsto_one_div_add_atTop_nhds_zero_nat
    · exact fun k => (abs_le.mp (hf k)).1
    exact fun k => (abs_le.mp (hf k)).2
  have ha := h Y B (tendsto_atTop_mono (fun k => (hr k).1) tendsto_id)
    (tendsto_atTop_mono (fun k => (hr k).2.1) tendsto_id)
    (ht fun k => (hr k).2.2.1) (ht fun k => (hr k).2.2.2)
  obtain ⟨k,hk⟩ := (ha.eventually (gt_mem_nhds he)).exists
  exact (hl k).not_ge hk.le

end
end Liouville.Sliding
