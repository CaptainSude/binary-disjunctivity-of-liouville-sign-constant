import Liouville.Mixture

namespace Liouville
open Filter Topology Finset
noncomputable section

/-- Choose the approximation index slowly, preserving the entire sequence of
windows. The same choice works for countably many real-valued tests. -/
theorem slow_diagonal (test : ℕ → ℕ → ℕ → ℝ) (limit : ℕ → ℕ → ℝ) (target : ℕ → ℝ)
    (rows : ∀ i r, Tendsto (test i r) atTop (𝓝 (limit i r)))
    (outer : ∀ i, Tendsto (limit i) atTop (𝓝 (target i))) :
    ∃ d : ℕ → ℕ, Tendsto d atTop atTop ∧
      ∀ i, Tendsto (fun n => test i (d n) n) atTop (𝓝 (target i)) := by
  classical
  let ok (r n : ℕ) := ∀ i ∈ range (r+1), dist (test i r n) (limit i r) < 1/((r:ℝ)+1)
  have he (r : ℕ) : ∀ᶠ n in atTop, ok r n := by
    exact (eventually_all_finset _).mpr fun i _ =>
      Metric.tendsto_nhds.mp (rows i r) _ (by positivity)
  let d (n : ℕ) := Nat.findGreatest (fun r => ok r n) n
  have hd : Tendsto d atTop atTop := by
    apply tendsto_atTop.2
    intro r
    filter_upwards [eventually_ge_atTop r, he r] with n hn hn'
    exact Nat.le_findGreatest hn hn'
  refine ⟨d,hd,fun i => Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  have hp : 0 < ε/2 := by positivity
  filter_upwards [he 0,hd.eventually (eventually_ge_atTop i),
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hd).eventually (gt_mem_nhds hp),
    Metric.tendsto_nhds.mp ((outer i).comp hd) _ hp] with n hn hi hs ht
  have hok : ok (d n) n := Nat.findGreatest_spec (P := fun r => ok r n) (Nat.zero_le n) hn
  have hl := (hok i (mem_range.mpr (Nat.lt_succ_of_le hi))).trans
    (show 1/((d n:ℝ)+1) < ε/2 from hs)
  exact (dist_triangle _ (limit i (d n)) _).trans_lt ((add_lt_add hl ht).trans_eq
    (add_halves ε))

/-- Select from a dense set of bounded generators. -/
theorem diagonal_closure {H : Type*} [MetricSpace H] {G : Set H} {v : H}
    (hv : v ∈ closure G) (test : ℕ → H → ℕ → ℝ) (limit : ℕ → H → ℝ)
    (rows : ∀ i x, x ∈ G → Tendsto (test i x) atTop (𝓝 (limit i x)))
    (cont : ∀ i, Continuous (limit i)) :
    ∃ a : ℕ → H, (∀ n, a n ∈ G) ∧ Tendsto a atTop (𝓝 v) ∧
      ∀ i, Tendsto (fun n => test i (a n) n) atTop (𝓝 (limit i v)) := by
  obtain ⟨x,hx,hlim⟩ := mem_closure_iff_seq_limit.mp hv
  obtain ⟨d,hd,ht⟩ := slow_diagonal (fun i r => test i (x r))
    (fun i r => limit i (x r)) (fun i => limit i v)
    (fun i r => rows i _ (hx r)) (fun i => ((cont i).tendsto v).comp hlim)
  exact ⟨x ∘ d,fun n => hx _,hlim.comp hd,ht⟩

end
end Liouville

namespace Liouville
open Filter Topology
noncomputable section

theorem diagonal_two {H : Type*} [MetricSpace H] {G : Set H} {v : H}
    (hv : v ∈ closure G) (f g : ℕ → H → ℕ → ℝ) (b c : ℕ → H → ℝ)
    (hf : ∀ i x, x ∈ G → Tendsto (f i x) atTop (𝓝 (b i x)))
    (hg : ∀ i x, x ∈ G → Tendsto (g i x) atTop (𝓝 (c i x)))
    (hb : ∀ i, Continuous (b i)) (hc : ∀ i, Continuous (c i)) :
    ∃ a : ℕ → H, (∀ n, a n ∈ G) ∧ Tendsto a atTop (𝓝 v) ∧
      (∀ i, Tendsto (fun n => f i (a n) n) atTop (𝓝 (b i v))) ∧
      ∀ i, Tendsto (fun n => g i (a n) n) atTop (𝓝 (c i v)) := by
  let test := fun i : ℕ => if i%2 = 0 then f (i/2) else g (i/2)
  let goal := fun i : ℕ => if i%2 = 0 then b (i/2) else c (i/2)
  have rows (i : ℕ) (x : H) (h : x ∈ G) : Tendsto (test i x) atTop (𝓝 (goal i x)) := by
    unfold test goal
    split
    · exact hf _ _ h
    · exact hg _ _ h
  have cont (i : ℕ) : Continuous (goal i) := by
    unfold goal
    split
    · exact hb _
    · exact hc _
  obtain ⟨a,ha,ht,hh⟩ := diagonal_closure hv test goal rows cont
  refine ⟨a,ha,ht,fun i => ?_,fun i => ?_⟩
  · simpa [test,goal] using hh (2*i)
  · simpa [test,goal,show (2*i+1)%2 = 1 by omega,show (2*i+1)/2 = i by omega] using hh (2*i+1)
end
end Liouville
