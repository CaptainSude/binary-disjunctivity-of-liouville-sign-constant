import Liouville.MarkLimit

namespace Liouville.Residues
open Filter Topology Finset
noncomputable section

namespace Honest
variable {X : ℕ → ℕ} (S : StableWindows X)

theorem attain : ∃ u : Honest X, value S u = best S := by
  classical
  let e := fun i : ℕ => 1/((i:ℝ)+1)
  have ep (i) : 0 < e i := by unfold e; positivity
  have et : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose w hw using fun i => approx S (ep i)
  let good (r n : ℕ) :=
    best S - 2*e r < cover (X n) ((w r).tape n) ∧
    ∀ i ∈ range (r+1), diff (X n) ((w i).tape n) ((w r).tape n) < e i + 2*e r
  have he (r : ℕ) : ∀ᶠ n in atTop, good r n := by
    have hb := (tendsto_order.mp (tends S (w r))).1 (best S - 2*e r)
      (by linarith [hw r,ep r])
    apply hb.and
    apply (eventually_all_finset _).mpr
    intro i _
    filter_upwards [close S (w i) (w r) (ep r)] with n hn
    linarith [hw i,hw r]
  let s (n : ℕ) := Nat.findGreatest (fun r => good r n) n
  have hs : Tendsto s atTop atTop := by
    apply tendsto_atTop.2
    intro r
    filter_upwards [eventually_ge_atTop r,he r] with n hn h
    exact Nat.le_findGreatest hn h
  have hg : ∀ᶠ n in atTop, good (s n) n := by
    filter_upwards [he 0] with n hn
    exact Nat.findGreatest_spec (P := fun r => good r n) (Nat.zero_le n) hn
  let d : Marks := fun n => (w (s n)).tape n
  have hp : PastApprox X d := by
    apply PastApprox.closure S
    intro ε hε
    obtain ⟨i,hi⟩ := ((tendsto_order.mp et).2 (ε/2) (by positivity)).exists
    refine ⟨w i,?_⟩
    filter_upwards [hg,hs.eventually (eventually_ge_atTop i),
      (tendsto_order.mp (et.comp hs)).2 (ε/4) (by positivity)] with n hn hn' hh
    change e (s n) < ε/4 at hh
    exact (hn.2 i (mem_range.mpr (Nat.lt_succ_of_le hn'))).le.trans (by linarith)
  let u : Honest X := ⟨d,fun n j => (w (s n)).valid n j,hp⟩
  refine ⟨u,le_antisymm (upper S u) ?_⟩
  have ht : Tendsto (fun n => best S - 2*e (s n)) atTop (𝓝 (best S)) := by
    simpa [Function.comp_def] using ((et.comp hs).const_mul 2).const_sub (best S)
  exact le_of_tendsto_of_tendsto ht (tends S u) (hg.mono fun _ hn => hn.1.le)

theorem unique {u v : Honest X} (hu : value S u = best S) (hv : value S v = best S) :
    Tendsto (fun n => diff (X n) (u.tape n) (v.tape n)) atTop (𝓝 0) := by
  have ht := (((tends S (union u v)).const_mul 2).sub (tends S u)).sub (tends S v)
  have hl : value S u ≤ value S (union u v) := by
    apply le_of_tendsto_of_tendsto (tends S u) (tends S (union u v))
    filter_upwards [S.positive] with n hn
    exact cover_mono hn fun j => merge_left _ _
  have hz : 2*value S (union u v) - value S u - value S v = 0 := by
    linarith [upper S (union u v)]
  rw [hz] at ht
  exact ht.congr (fun n => (diff_union u.valid v.valid _ _).symm)

/-- Every other truthful remote marking adds only a vanishing mass of sites. -/
theorem dominates {u : Honest X} (hu : value S u = best S) (v : Honest X) :
    Tendsto (fun n => diff (X n) (u.tape n) (combine u.tape v.tape n)) atTop (𝓝 0) := by
  refine unique S (v := union u v) hu (le_antisymm (upper S _) ?_)
  rw [← hu]
  apply le_of_tendsto_of_tendsto (tends S u) (tends S (union u v))
  filter_upwards [S.positive] with n hn
  exact cover_mono hn fun j => merge_left _ _

end Honest

/-- Maximality is relative to all exact arrays with finite predictors at
every fixed distance into the past, along this same subsequence. -/
theorem maximal_remote {X : ℕ → ℕ} (hx : Tendsto X atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ d : Marks,
      ExactMarks d ∧ PastApprox (X ∘ φ) d ∧
      (∀ v : Marks, ExactMarks v → PastApprox (X ∘ φ) v →
        Tendsto (fun n => diff (X (φ n)) (d n) (combine d v n)) atTop (𝓝 0)) ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ a : ℕ in atTop, ∀ᶠ n in atTop,
        entropy (X (φ n)) ((X (φ n))^2) (labels (d n) a) ≤ a*ε) := by
  obtain ⟨ψ,p,hψ,hp⟩ := extract_laws hx
  obtain ⟨θ,hθ,he⟩ := past_zero_rate (hx.comp hψ.tendsto_atTop)
  let φ := ψ ∘ θ
  have hm : StrictMono φ := hψ.comp hθ
  have S : StableWindows (X ∘ φ) :=
    ⟨hx.comp hm.tendsto_atTop,fun k z => ⟨p ⟨k,z⟩,(hp k z).comp hθ.tendsto_atTop⟩⟩
  obtain ⟨d,hd⟩ := Honest.attain S
  exact ⟨φ,hm,d.tape,d.valid,d.past,fun v hv hp' =>
    Honest.dominates S hd ⟨v,hv,hp'⟩,he d.tape d.past⟩

end
end Liouville.Residues
