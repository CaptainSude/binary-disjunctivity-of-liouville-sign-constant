import Liouville.Marks

namespace Liouville.Residues
open Finset Filter Topology
noncomputable section

structure StableWindows (X : ℕ → ℕ) : Prop where
  grow : Tendsto X atTop atTop
  laws : ∀ l (z : Signs l), ∃ p : ℝ,
    Tendsto (fun n => law (X n) ((X n)^2) (history 0 l) z) atTop (𝓝 p)

namespace StableWindows
variable {X : ℕ → ℕ} (S : StableWindows X)

include S

theorem positive : ∀ᶠ n in atTop, 0 < mass (X n) ((X n)^2) := by
  filter_upwards [S.grow.eventually (eventually_ge_atTop 2)] with n hn
  exact lt_of_lt_of_le (by norm_num) (harm_lower hn)

theorem finite_limit (k : ℕ) (f : Signs k → Label) :
    ∃ c, Tendsto (fun n => cover (X n) (f ∘ earlier 0 k 0)) atTop (𝓝 c) := by
  choose p hp using S.laws k
  refine ⟨∑ z, p z * markedSite (f z),?_⟩
  have ht := tendsto_finset_sum univ (fun z _ => (hp z).mul_const (markedSite (f z)))
  apply ht.congr'
  filter_upwards [S.positive] with n hn
  dsimp only [cover,Function.comp_apply]
  rw [eq_div_iff hn.ne',mul_comm]
  exact (group_words _ _ (history 0 k) hn (fun z => markedSite (f z))).symm

theorem limit {u : Marks} (hu : PastApprox X u) :
    ∃ c, Tendsto (fun n => cover (X n) (u n)) atTop (𝓝 c) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε he
  obtain ⟨k,f,hf⟩ := hu (ε/5) (by positivity) 0
  obtain ⟨c,hc⟩ := S.finite_limit k f
  have ht : ∀ᶠ n in atTop, dist (cover (X n) (u n)) c < ε/2 := by
    filter_upwards [S.positive,hf,Metric.tendsto_nhds.mp hc (ε/5) (by positivity)]
      with n hn h h'
    let v := f ∘ earlier 0 k 0
    have hd : diff (X n) v (u n) ≤ ε/5 := (div_le_iff₀ hn).mpr (by rw [mul_comm]; exact h)
    have h1 := (cover_dist hn v (u n)).trans hd
    rw [dist_comm] at h1
    exact (dist_triangle _ (cover (X n) v) _).trans_lt (by unfold v at *; linarith)
  obtain ⟨N,hN⟩ := eventually_atTop.1 ht
  refine ⟨N,fun m hm n hn => ?_⟩
  exact (dist_triangle_right _ _ c).trans_lt (by linarith [hN m hm,hN n hn])

end StableWindows

structure Honest (X : ℕ → ℕ) where
  tape : Marks
  valid : ExactMarks tape
  past : PastApprox X tape

namespace Honest
variable {X : ℕ → ℕ}

def blank (X : ℕ → ℕ) : Honest X where
  tape := fun _ _ => 0
  valid := fun _ _ => Or.inl rfl
  past := by
    intro δ hd gap
    refine ⟨0,fun _ => 0,Eventually.of_forall fun n => ?_⟩
    simp [weightedSum,miss]
    exact mul_nonneg (sum_nonneg fun i _ => by positivity) hd.le

def union (u v : Honest X) : Honest X :=
  ⟨combine u.tape v.tape,u.valid.combine_valid v.valid,u.past.combine_valid v.past⟩

variable (S : StableWindows X)

def value (u : Honest X) := (S.limit u.past).choose

theorem tends (u : Honest X) :
    Tendsto (fun n => cover (X n) (u.tape n)) atTop (𝓝 (value S u)) :=
  (S.limit u.past).choose_spec

def best := sSup (Set.range (value S))

theorem upper (u : Honest X) : value S u ≤ best S := by
  have hb : BddAbove (Set.range (value S)) := by
    refine ⟨1,?_⟩
    rintro _ ⟨v,rfl⟩
    apply le_of_tendsto (tends S v)
    filter_upwards [S.positive] with n hn
    exact (cover_unit hn _).2
  exact le_csSup hb ⟨u,rfl⟩

theorem approx {ε : ℝ} (he : 0 < ε) :
    ∃ u : Honest X, best S - ε < value S u := by
  letI : Nonempty (Honest X) := ⟨blank X⟩
  obtain ⟨_,⟨u,rfl⟩,hu⟩ := exists_lt_of_lt_csSup (Set.range_nonempty (value S))
    (show best S - ε < best S by linarith)
  exact ⟨u,hu⟩

theorem close (u v : Honest X) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, diff (X n) (u.tape n) (v.tape n) <
      (best S - value S u) + (best S - value S v) + ε := by
  have ht := (((tends S (union u v)).const_mul 2).sub (tends S u)).sub (tends S v)
  have hl : 2 * value S (union u v) - value S u - value S v <
      (best S - value S u) + (best S - value S v) + ε := by
    linarith [upper S (union u v)]
  filter_upwards [(tendsto_order.mp ht).2 _ hl] with n hn
  rw [diff_union u.valid v.valid]
  exact hn

end Honest

theorem PastApprox.closure {X : ℕ → ℕ} (S : StableWindows X) (d : Marks)
    (h : ∀ ε : ℝ, 0 < ε → ∃ u : Honest X,
      ∀ᶠ n in atTop, diff (X n) (u.tape n) (d n) ≤ ε) : PastApprox X d := by
  intro δ hd gap
  obtain ⟨u,hu⟩ := h (δ/2) (by positivity)
  obtain ⟨k,f,hf⟩ := u.past (δ/2) (by positivity) gap
  refine ⟨k,f,?_⟩
  filter_upwards [hu,hf,S.positive] with n hn hm hp
  have he (a b c : Label) : miss a c ≤ miss a b + miss b c := by
    unfold miss
    split_ifs <;> first | norm_num1; done | grind
  refine (sum_control (fun j => he (f (earlier 0 k gap j)) (u.tape n j) (d n j))).trans ?_
  have ht := (div_le_iff₀ hp).mp hn
  linarith

end
end Liouville.Residues
