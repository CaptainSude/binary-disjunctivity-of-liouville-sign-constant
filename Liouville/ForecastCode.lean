import Liouville.BookError
namespace Liouville.Residues.Cyclic
open Finset Filter Topology
noncomputable section
variable {k W d B T x M : ℕ} {γ e : ℝ}

/-- At any fixed accuracy the approximating Boolean blocks admit lists
of arbitrarily small exponential rate, uniformly on sufficiently long tiles. -/
def ShortLists : TestClass := fun allowed =>
  ∀ e : ℝ, 0 < e → ∀ z : ℝ, 0 < z → ∀ᶠ B in atTop, ∃ D : BitBook B,
    Real.log D.size ≤ B*z ∧ ∀ᶠ T in atTop, ∀ b, (allowed T b ∨ b = fun _ => false) → D.Fits T e b

theorem bitAt_mem (s : Tests) (i : Fin d) : bitAt s i ∈ s ∨ bitAt s i = fun _ => false := by
  by_cases h : i.val < s.length
  · left
    simp [bitAt,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]
  · right
    simp [bitAt,List.getD_eq_getElem?_getD,List.getElem?_eq_none (le_of_not_gt h)]

theorem Family.local_loss {D : TileScale k W γ} (R : Family D)
    (h : Nonempty (InverseAt D M R.c (R.allowed (D.B*M)))) (hm : 0 < M)
    {A : ℕ → ℝ} (ha : ∀ i, A i ∈ Set.Icc (0:ℝ) 1)
    (book : BitBook B) (fits : ∀ b, (R.allowed (D.B*M) b ∨ b = fun _ => false) →
      book.Fits (D.B*M) e b) (x j : ℕ) (τ : ℝ) :
    ∑ a ∈ range (D.B*M), book.loss R.depth (labels (fun i => forecast τ (R.projected x M A i))
      B (x+1+D.B*M*j+a)) ≤ R.depth*(B*((D.B*M:ℕ)*e)) + B*(B:ℝ) := by
  let T := D.B*M
  let s := R.cuts x M A j
  have hg := R.tests_good h hm (A := onTile A x T j) (fun _ => ha _)
  have hs : s.length ≤ R.depth := hg.1
  have hf (i : Fin R.depth) : book.Fits T e (bitAt s i) := by
    apply fits
    exact (bitAt_mem s i).imp (fun hb => hg.2.1 _ hb) id
  let F := fun a => forecast τ (project T s (onTile A x T j) a)
  obtain ⟨tab,ht⟩ := table_exists hs (f := F) (fun i l he =>
    congrArg (forecast τ) (project_respects T s _ i l he))
  apply book.tile_loss s hf _ tab
  intro a hh i
  rw [ht]
  change forecast τ (R.projected x M A (x+1+T*j+a+i.val)) = _
  rw [Nat.add_assoc _ a]
  exact congrArg (forecast τ) (assembled_read x (R.cuts x M A) A j
    (show a+i.val < T by omega))

theorem book_mean {Q : Tape} (D : BitBook B) (hB : 0 < B) (he : 0 < e)
    (hx : 2 ≤ x) (ht : 0 < T) (hb : (B:ℝ) ≤ T*e)
    (tail : 1/((x:ℝ)+1)*T ≤ mass x (x^2)*e)
    (hl : ∀ j, ∑ a ∈ range T, D.loss d (labels Q B (x+1+T*j+a)) ≤
      d*(B*(T*e)) + B*(B:ℝ)) :
    weightedSum x (x^2) (fun n => D.loss d (labels Q B n)) ≤
      mass x (x^2)*(B*((d+2:ℝ)*e)) := by
  have hp : 0 < (B:ℝ) := by exact_mod_cast hB
  let f := fun n => D.loss d (labels Q B n)
  have hf (n : ℕ) : f n / B ≤ 1 :=
    (div_le_one hp).mpr (BitBook.mistake_max _ _)
  have h (j : ℕ) : ∑ i ∈ range T, f (x+1+T*j+i)/B ≤ T*((d+1:ℝ)*e) := by
    rw [← sum_div,div_le_iff₀ hp]
    exact (hl j).trans (by linarith [mul_le_mul_of_nonneg_left hb hp.le])
  have hh := tile_harmonic hx ht (by positivity) hf h tail
  have hm : 0 < mass x (x^2) := by linarith [harm_lower hx]
  unfold meanOn weightedSum at hh
  simp only [← mul_div_assoc,← sum_div] at hh
  rw [div_le_iff₀ hm,div_le_iff₀ hp] at hh
  exact hh.trans_eq (by ring)

end
end Liouville.Residues.Cyclic

namespace Liouville.WindowCore
open Filter Topology Residues Residues.Cyclic
noncomputable section
variable {k : ℕ} {w : Fin k → Bit} (A : WindowCore w)

theorem forecast_code (pnt : PrimeAsymptotics) (hk : 0 < k)
    (hs : ShortLists A.family.allowed) {e z : ℝ} (he : 0 < e) (hz : 0 < z) :
    ∀ᶠ B in atTop, ∃ D : BitBook B, Real.log D.size ≤ B*z ∧
      ∀ᶠ n in atTop, weightedSum (A.X n) (A.X n^2)
        (fun j => D.loss A.family.depth (labels (A.Q n) B j)) ≤
        mass (A.X n) (A.X n^2)*(B*((A.family.depth+2:ℝ)*e)) := by
  have hg := selected_good pnt.dyadic hk w (half_pos A.hp)
  let P := selected w (A.ε/2)
  let L (n : ℕ) := A.scale.B * P (A.X n)
  have hM := hg.grows.comp A.grows
  have ht : Tendsto L atTop atTop := tendsto_atTop.2 (fun m =>
    (hM.eventually (eventually_ge_atTop m)).mono (fun n hn =>
      hn.trans (Nat.le_mul_of_pos_left _ A.scale.pos)))
  have htail := good_shift hg (show 0 < e/(A.scale.B:ℝ) by have := A.scale.pos; positivity)
  filter_upwards [hs e he z hz,eventually_ge_atTop 1] with B hB hb
  obtain ⟨D,hz',hD⟩ := hB
  refine ⟨D,hz',?_⟩
  have hl : Tendsto (fun n => (L n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp ht
  filter_upwards [ht.eventually hD,hM.eventually A.family.available,
    hM.eventually (eventually_ge_atTop 1),A.grows.eventually (eventually_ge_atTop 2),
    A.grows.eventually htail,hl.eventually (eventually_ge_atTop (B/e))] with n hf ha hm hx h hs'
  have hpos := A.scale.pos
  rw [← mul_div_assoc,le_div_iff₀ (by positivity : 0 < (A.scale.B:ℝ))] at h
  have hq : 1/((A.X n:ℝ)+1)*((L n):ℝ) ≤ mass (A.X n) (A.X n^2)*e := by
    change 1/((A.X n:ℝ)+1)*((2*P (A.X n):ℕ):ℝ)*2*A.scale.B ≤ _ at h
    unfold L
    push_cast at h ⊢
    linarith [mul_nonneg (show 0 ≤ mass (A.X n) (A.X n^2) by linarith [harm_lower hx]) he.le]
  exact book_mean D hb he hx (Nat.mul_pos hpos hm) ((div_le_iff₀ he).mp hs') hq
    (fun j => A.family.local_loss ha hm (A.remote.predictor.unit (A.remote.sub n)) D hf
      (A.X n) j A.τ)

end
end Liouville.WindowCore
