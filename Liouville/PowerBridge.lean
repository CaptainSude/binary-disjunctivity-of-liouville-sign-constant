import Liouville.GroupPowers

namespace Liouville
open Windows Residues Residues.Cyclic Filter Topology Subgrid
noncomputable section
namespace OrbitPredictor.TestMenus
section

variable {k : ℕ} {X : ℕ → ℕ} {Q : Marks} {P : OrbitPredictor k X Q}
    {hx : Tendsto X atTop atTop} {S : SeedLimits (P.predictor hx)}
    {M : TestMenus P.a (X ∘ S.φ)} {L : P.Library hx S}

theorem Captures.uniform_moment (h : M.Captures L) (hm : MertensInput) (i m K p : ℕ) (j : Fin (K+1))
    {δ : ℝ} (hd : 0 < δ) :
    let B := L.atoms.basis hx
    let u := B.part hm L.depth i m (Nat.succ_pos K) j
    ∃ b r, let w := B.approxRow hm L.depth (i+1) b r
           ‖B.target hm L.depth i u - B.data.W.space.inc w‖ < δ ∧
      (∀ᶠ n in (along : Filter ℕ), B.moment p w n ≤ 1 + 2^(2*p+2)*B.moment p u n) ∧
      ∀ c, ∀ᶠ n in (along : Filter ℕ), ∀ g ∈ M.menu (i+1) c (B.family.chosen.φ n),
        score (B.data.W.X n) ((u-w).val n) g < δ := by
  intro B u
  obtain ⟨b,r,hr,hp⟩ := B.moment_dense hm L.depth i p u (half_pos hd)
  let w := B.approxRow hm L.depth (i+1) b r
  refine ⟨b,r,hr.trans (half_lt_self hd),hp,fun c => ?_⟩
  let q : Query := ⟨i,m,b,r,K,j,c⟩
  obtain ⟨l,hl⟩ := h q
  have he := ((tendsto_one_div_add_atTop_nhds_zero_nat.comp
    B.family.chosen.mono.tendsto_atTop).mono_left (Ultrafilter.of_le atTop)).eventually
      (gt_mem_nhds (half_pos hd))
  filter_upwards [B.pair_small hm L.depth i l u w hr,he] with n hn hn'
  intro g hg
  exact (hl (B.family.chosen.φ n) g hg).trans_lt ((add_lt_add hn hn').trans_eq (add_halves _))


end
variable {k : ℕ} {X : ℕ → ℕ} {Q : Marks} {P : OrbitPredictor k X Q}
    {hx : Tendsto X atTop atTop} {S : SeedLimits (P.predictor hx)}
    (M : TestMenus P.a (X ∘ S.φ)) (hm : MertensInput)

def PowerSamples : Prop :=
  let L := M.chosen
  let B := L.atoms.basis hx
  ∀ i m K : ℕ, ∀ j l : Fin (K+1), j ≠ l →
    let u := B.part hm L.depth i m (Nat.succ_pos K) j
    let v := B.part hm L.depth i m (Nat.succ_pos K) l
    ∃ A : ℝ, 0 ≤ A ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
      ∀ τ : ℝ, 0 < τ → τ ≤ 1 → ∃ δ : ℝ, 0 < δ ∧ ∃ c p : ℕ,
        ∀ b r, let w := B.approxRow hm L.depth (i+1) b r
               ‖B.target hm L.depth i u - B.data.W.space.inc w‖ < δ →
               ∀ᶠ n in (along : Filter ℕ),
                 B.moment p u n ≤ powerCost (2*p+2) →
                 B.moment p w n ≤ 1 + 2^(2*p+2)*powerCost (2*p+2) →
                 (∀ g ∈ M.menu (i+1) c (B.family.chosen.φ n),
                   score (B.data.W.X n) ((u-w).val n) g < δ) →
                 Nonempty (LiftSample (B.data.W.pair (u-w) v n) ε C τ A)

theorem powerTests (hs : M.PowerSamples hm) :
    (M.chosen.atoms.basis hx).CountableTests hm M.chosen.depth := by
  intro i m K hk j l hj
  cases K with
  | zero => omega
  | succ K =>
    obtain ⟨A,ha,h⟩ := hs i m K j l hj
    refine ⟨A,ha,fun ε he => ?_⟩
    obtain ⟨C,hC,hc⟩ := h ε he
    refine ⟨C,hC,fun τ ht hu => ?_⟩
    obtain ⟨δ,hd,c,p,hδ⟩ := hc τ ht hu
    have hcap : M.Captures M.chosen := M.library.choose_spec.1
    obtain ⟨b,r,hr,hp,hs'⟩ := hcap.uniform_moment hm i m K p j (lt_min hd ht)
    refine ⟨_,(lt_min_iff.mp hr).2.le,?_⟩
    apply Eventually.frequently
    let B := M.chosen.atoms.basis hx
    filter_upwards [B.part_powers hm M.chosen.depth i m p K j,hp,hs' c,hδ b r (lt_min_iff.mp hr).1] with n hu' hpn hn hn'
    exact hn' hu' (hpn.trans (by gcongr)) (fun g hg => (lt_min_iff.mp (hn g hg)).1)

def PowerEstimates : Prop :=
  ∃ hs : M.PowerSamples hm, Nonempty ((M.chosen.atoms.basis hx).SampleReturns hm
    M.chosen.depth (M.powerTests hm hs))

theorem powerEstimates (h : M.PowerEstimates hm) : M.chosen.estimates hm := by
  obtain ⟨hs,hr⟩ := h
  exact ⟨M.powerTests hm hs,hr⟩

end OrbitPredictor.TestMenus
open OrbitPredictor

def PowerInput (hm : MertensInput) (k : ℕ) (admit : OrbitClass → Prop) : Prop :=
  ∀ (O : OrbitClass), admit O → ∀ (d : ℕ) (b : ℝ), 0 < b →
    ∀ (X : ℕ → ℕ) (Q : Marks) (hx : Tendsto X atTop atTop)
      (F : ForecastRows k X Q (O.tables d) b),
      ∃ (a : ℝ) (ha : 0 < a) (hu : 8*a < 1) (hab : 9*a ≤ b),
        let P := F.orbit hx ha hu hab
        ∀ S : SeedLimits (P.predictor hx), ∃ M : TestMenus P.a (X ∘ S.φ),
          TestMenus.PowerEstimates (S := S) M hm

theorem PowerInput.library {hm : MertensInput} {k : ℕ} {admit : OrbitClass → Prop}
    (h : PowerInput hm k admit) : LibraryInput hm k admit := by
  intro O ho d b hb X Q hx F
  obtain ⟨a,ha,hu,hab,hM⟩ := h O ho d b hb X Q hx F
  refine ⟨a,ha,hu,hab,fun S => ?_⟩
  obtain ⟨M,he⟩ := hM S
  exact ⟨_,TestMenus.powerEstimates (S := S) M hm he⟩

theorem disjunctive_of_powers (odd : OddInput) (pnt : PrimeAsymptotics) (hm : MertensInput)
    (inputs : ∀ k ≥ 4, DenseInput k ∧ ∃ eligible : OrbitCharts → Prop,
      ChartInverse k eligible ∧ PowerInput hm k (ChartClass eligible)) :
    Disjunctive number := by
  apply disjunctive_of_charts odd pnt hm
  intro k hk
  obtain ⟨hd,E,hi,hl⟩ := inputs k hk
  exact ⟨hd,E,hi,hl.library⟩

end
end Liouville
