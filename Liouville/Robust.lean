import Liouville.Almost
namespace Liouville.Residues
open Filter Topology Finset
noncomputable section

namespace StableWindows
variable {X : ℕ → ℕ} (S : StableWindows X)
include S

theorem ceiling_attained : ∃ u : Honest X, ceiling X ≤ Honest.value S u := by
  classical
  let e := fun i : ℕ => 1/((i:ℝ)+1)
  have ep (i) : 0 < e i := by unfold e; positivity
  have et : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose t ht hs using fun i => tolerance X (ep i)
  let δ := fun i => min (e i) (t i/2)
  have dp (i) : 0 < δ i := lt_min (ep i) (by have := ht i; positivity)
  have de (i) : δ i ≤ e i := min_le_left _ _
  have dt (i) : δ i ≤ t i/2 := min_le_right _ _
  choose w hw ha using fun i => S.choose_marks (dp i) (ep i)
  let good (r n : ℕ) :=
    ceiling X - 2*e r < cover (X n) (correct (w r) n) ∧
    ∀ i ∈ range (r+1), e r ≤ t i/2 →
      diff (X n) (w i n) (correct (w r) n) ≤ 4*e i + 2*e r
  have he (r : ℕ) : ∀ᶠ n in atTop, good r n := by
    apply Eventually.and
    · filter_upwards [ha r,S.positive] with n hn hp
      have h := (cover_dist hp (w r n) (correct (w r) n)).trans hn.1
      rw [Real.dist_eq] at h
      linarith [hn.2,de r,(abs_le.mp h).2]
    apply (eventually_all_finset _).mpr
    intro i _
    by_cases h : e r ≤ t i/2
    · have hu : ∀ᶠ n in atTop, errors X (combine (w i) (w r)) n ≤ t i := by
        filter_upwards [ha i,ha r,S.positive] with n hi hr hp
        exact (merge_errors _ _ hp).trans (by linarith [hi.1,hr.1,de r,dt i])
      filter_upwards [ha i,ha r,S.positive,S.cap_bound _ ((hw i).combine_valid (hw r)) hu
        (hs i)] with n hi hr hp hb
      intro _
      exact (diff_correct _ _ hp).trans (by linarith [hi.1,hi.2,hr.1,hr.2,de i,de r])
    · exact Eventually.of_forall fun _ h' => (h h').elim
  let s (n : ℕ) := Nat.findGreatest (fun r => good r n) n
  have hg : Tendsto s atTop atTop := by
    apply tendsto_atTop.2
    intro r
    filter_upwards [eventually_ge_atTop r,he r] with n hn h
    exact Nat.le_findGreatest hn h
  have hok : ∀ᶠ n in atTop, good (s n) n := by
    filter_upwards [he 0] with n hn
    exact Nat.findGreatest_spec (P := fun r => good r n) (Nat.zero_le n) hn
  let d : Marks := fun n => correct (w (s n)) n
  have hp : PastApprox X d := by
    apply past_closed S
    intro ε hε
    obtain ⟨i,hi⟩ := ((tendsto_order.mp et).2 (ε/8) (by positivity)).exists
    refine ⟨w i,hw i,?_⟩
    have ht' := ht i
    filter_upwards [hok,hg.eventually (eventually_ge_atTop i),
      (tendsto_order.mp (et.comp hg)).2 (min (ε/4) (t i/2)) (by positivity)]
      with n hn hn' hh
    obtain ⟨h1,h2⟩ := lt_min_iff.mp hh
    exact (hn.2 i (mem_range.mpr (Nat.lt_succ_of_le hn')) h2.le).trans
      (by change e (s n) < ε/4 at h1; linarith)
  let u : Honest X := ⟨d,fun n j => correct_exact _ n j,hp⟩
  refine ⟨u,?_⟩
  have hl : Tendsto (fun n => ceiling X - 2*e (s n)) atTop (𝓝 (ceiling X)) := by
    simpa [Function.comp_def] using ((et.comp hg).const_mul 2).const_sub (ceiling X)
  exact le_of_tendsto_of_tendsto hl (Honest.tends S u) (hok.mono fun _ hn => hn.1.le)

theorem ceiling_eq : ceiling X = Honest.best S := by
  obtain ⟨u,hu⟩ := S.ceiling_attained
  refine le_antisymm (hu.trans (Honest.upper S u)) ?_
  obtain ⟨v,hv⟩ := Honest.attain S
  rw [← hv]
  letI : Nonempty (Set.Ioi (0:ℝ)) := ⟨⟨1,by norm_num⟩⟩
  apply le_csInf (Set.range_nonempty _)
  rintro _ ⟨t,rfl⟩
  exact S.honest_le _ t.property

end StableWindows

def omitted (a d : Label) : ℝ := if a ≠ 0 ∧ a ≠ d then 1 else 0

def leakage (x : ℕ) (a d : Tape) :=
  weightedSum x (x^2) (fun j => omitted (a j) (d j)) / mass x (x^2)

variable {X : ℕ → ℕ}

theorem leakage_bound (a d : Marks) (hd : ExactMarks d) {n : ℕ}
    (hp : 0 < mass (X n) ((X n)^2)) :
    leakage (X n) (a n) (d n) ≤
      cover (X n) (combine d a n) - cover (X n) (d n) + errors X a n := by
  have he (j : ℕ) : omitted (a n j) (d n j) ≤
      markedSite (combine d a n j) - markedSite (d n j) + miss (a n j) (correct a n j) := by
    have h := hd n j
    unfold omitted markedSite combine merge miss correct
    split_ifs <;> first | norm_num1; done | grind
  unfold leakage cover errors diff weightedSum
  rw [← sub_div,← add_div]
  apply div_le_div_of_nonneg_right _ hp.le
  rw [← sum_sub_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  rw [← mul_sub,← mul_add]
  exact mul_le_mul_of_nonneg_left (he _) (by positivity)

theorem Honest.robust (S : StableWindows X) {d : Honest X}
    (hd : Honest.value S d = Honest.best S) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a : Marks, PastApprox X a →
      (∀ᶠ n in atTop, errors X a n ≤ δ) →
        ∀ᶠ n in atTop, leakage (X n) (a n) (d.tape n) < ε := by
  obtain ⟨t,ht,hc⟩ := StableWindows.tolerance X (show 0 < ε/3 by positivity)
  refine ⟨min t (ε/3),by positivity,?_⟩
  intro a ha hb
  have hz : correct d.tape = d.tape := by
    funext n j
    unfold correct
    rcases d.valid n j with h|h <;> simp [h]
  have hu : ∀ᶠ n in atTop, errors X (combine d.tape a) n ≤ t := by
    filter_upwards [S.positive,hb] with n hn h
    have h0 : errors X d.tape n = 0 := by simp [errors,hz,diff,weightedSum,miss]
    exact (merge_errors _ _ hn).trans (by rw [h0,zero_add]; exact (le_min_iff.mp h).1)
  have hl := (tendsto_order.mp (Honest.tends S d)).1 (ceiling X - ε/3)
    (by rw [S.ceiling_eq,hd]; linarith)
  filter_upwards [S.positive,hb,hl,S.cap_bound _ (d.past.combine_valid ha) hu hc]
    with n hn h h1 h2
  exact (leakage_bound _ _ d.valid hn).trans_lt (by linarith [(le_min_iff.mp h).2])

theorem robust_remote {X : ℕ → ℕ} (hx : Tendsto X atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ d : Marks,
      ExactMarks d ∧ PastApprox (X ∘ φ) d ∧
      (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ a : Marks, PastApprox (X ∘ φ) a →
        (∀ᶠ n in atTop, errors (X ∘ φ) a n ≤ δ) →
        ∀ᶠ n in atTop, leakage (X (φ n)) (a n) (d n) < ε) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ a : ℕ in atTop, ∀ᶠ n in atTop,
        entropy (X (φ n)) ((X (φ n))^2) (labels (d n) a) ≤ a*ε) := by
  obtain ⟨ψ,p,hψ,hp⟩ := extract_laws hx
  obtain ⟨θ,hθ,he⟩ := past_zero_rate (hx.comp hψ.tendsto_atTop)
  let φ := ψ ∘ θ
  have hm : StrictMono φ := hψ.comp hθ
  have S : StableWindows (X ∘ φ) :=
    ⟨hx.comp hm.tendsto_atTop,fun k z => ⟨p ⟨k,z⟩,(hp k z).comp hθ.tendsto_atTop⟩⟩
  obtain ⟨d,hd⟩ := Honest.attain S
  exact ⟨φ,hm,d.tape,d.valid,d.past,fun _ h => Honest.robust S hd h,he d.tape d.past⟩

end
end Liouville.Residues
