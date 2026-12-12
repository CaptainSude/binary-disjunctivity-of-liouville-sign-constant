import Liouville.Splice
namespace Liouville
open Filter Topology Residues Residues.Cyclic
noncomputable section
variable {k : ℕ} {w : Fin k → Bit}

/-- The remaining limit model records actual normalized slice correlations.
It can pass to a further subsequence of a coverage-convergent sequence. -/
structure SliceModel (k : ℕ) (X : ℕ → ℕ) (Q : Marks) where
  H : Type
  E : Type
  [nH : NormedAddCommGroup H]
  [iH : InnerProductSpace ℝ H]
  [complete : CompleteSpace H]
  [nE : NormedAddCommGroup E]
  [iE : InnerProductSpace ℝ E]
  C : CountModel H E
  D : Set H
  closed : IsClosed D
  convex : Convex ℝ D
  clip : H → H
  cut : ℕ → E → E
  inside : ∀ y, clip y ∈ D
  comm : ∀ j y, C.J j (clip y) = cut j (C.J j y)
  nearest : ∀ j x, x ∈ D → ∀ z, ‖z - cut j z‖ ≤ ‖C.R j x - z‖
  generators : Generators C D
  seed : H
  member : seed ∈ D
  tile : ℕ → Set H
  subset : ∀ i, tile i ⊆ generators.G
  approx : ∀ i, D ∩ C.W i ⊆ closure (tile i)
  tests : ∀ v ∈ D, C.U v = v → (∀ i, v ∈ C.W i) →
    ∀ c : ℕ → H, (∀ a, c a ∈ tile (4*(a+1)+2)) → (∀ a, ‖v - c a‖ < tolerance a) →
    ∀ R : generators.Comparisons v c, ReturnData R
  sub : ℕ → ℕ
  grows : Tendsto sub atTop atTop
  a : ℝ
  pos : 0 < a
  small : 8*a < 1
  g : ℕ → ℕ → ℝ
  bound : ∀ n t, |g n t| ≤ 1
  close : ∀ᶠ n in atTop, meanOn (X (sub n))
    (fun t => |readTape (Q (sub n)) t - g n t|) ≤ 1/(2*k)
  nets : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, TileNet (blockLen a (X (sub n))) (g n) ε
  corr : ∀ j, Tendsto (fun n => sliceValue a j (X (sub n)) (g n)) atTop (𝓝 (C.L j seed))

attribute [local instance] SliceModel.nH SliceModel.iH SliceModel.complete SliceModel.nE SliceModel.iE

theorem SliceModel.windows {X : ℕ → ℕ} {Q D : Marks} {m : ℝ}
    (S : SliceModel k X Q) (hm : MertensInput) (hk : 0 < k)
    (hx : Tendsto X atTop atTop) (h : LowRate X D) (hv : ExactMarks D)
    (hc : Tendsto (fun n => cover (X n) (D n)) atTop (𝓝 m))
    (hq : ∀ᶠ n in atTop, k*diff (X n) (Q n) (D n) ≤ 1/4) :
    ∀ j, ∀ ε : ℝ, 0 < ε → Nonempty (SeedWindow j m (1/k) (S.C.L j S.seed) ε) := by
  have hb : Tendsto (fun n => blockLen S.a (X (S.sub n))) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((radius_grows S.pos).comp (hx.comp S.grows))
  intro j
  apply (h.subseq S.grows).seed_forecast hk (fun n => hv (S.sub n)) (hx.comp S.grows) hb
    ((block_sublinear hm S.pos S.small).comp (hx.comp S.grows)) (hc.comp S.grows)
    S.bound (S.grows.eventually hq) S.close
  intro ε he
  apply Eventually.frequently
  have ht := (hx.comp S.grows).eventually
    ((tendsto_order.mp (band_period S.small)).2 (ε/2) (by positivity))
  filter_upwards [ht,splice_eventually hb he (S.nets ε he),(hx.comp S.grows).eventually (eventually_ge_atTop 2),
    ((radius_grows S.pos).comp (hx.comp S.grows)).eventually (logBand_size hm j),
    (tendsto_order.mp (S.corr j)).2 (S.C.L j S.seed + ε) (by linarith)]
    with n hp hn hX hband hs
  simp only [Function.comp_apply] at hX hp hband
  have hmass := harm_lower hX
  have hp' : 0 < mass (X (S.sub n)) (X (S.sub n)^2) := by linarith
  exact tests_of_slice hp' he hband
    (hp.le.trans (by linarith [mul_le_mul_of_nonneg_right hmass he.le])) hn hs.le
def SliceInput (k : ℕ) (structured : TestClass) : Prop :=
  ∀ w : Fin k → Bit, ∀ A : WindowCore w, A.τ < 1/2 → structured A.family.allowed →
    ∀ φ : ℕ → ℕ, StrictMono φ → Nonempty (SliceModel k (A.X ∘ φ) (A.Q ∘ φ))

theorem SliceInput.count (hm : MertensInput) (hk : 0 < k)
    {structured : TestClass} (h : SliceInput k structured) : LowRateCountInput k structured := by
  refine ⟨1/4,by norm_num,by norm_num,?_⟩
  intro w A ht hs φ hφ m _ hc hr hv hq
  obtain ⟨S⟩ := h w A ht hs φ hφ
  have hw := S.windows hm hk (A.grows.comp hφ.tendsto_atTop) hr hv hc (hq.mono fun _ hn => hn.le)
  let data : PredictionData S.C :=
    ⟨S.D,S.closed,S.convex,S.clip,S.cut,S.inside,S.comm,S.nearest,S.generators,
      m,1/k,S.seed,S.member,hw,S.tile,S.subset,S.approx,S.tests⟩
  refine ⟨⟨S.H,S.E,S.C,data,φ ∘ S.sub,hφ.tendsto_atTop.comp S.grows,hc.comp S.grows,?_⟩⟩
  change (k:ℝ)*(1/k) ≤ 1
  rw [mul_one_div, div_self (by positivity)]

theorem disjunctive_of_slices (odd : OddInput) (pnt : PrimeAsymptotics) (hm : MertensInput)
    (inputs : ∀ k ≥ 4, ∃ structured : TestClass, (∀ allowed, structured allowed → RealCovers allowed) ∧
      FirstInputs k structured ∧ SliceInput k structured) : Disjunctive number := by
  apply disjunctive_of_rates odd pnt
  intro k hk
  obtain ⟨s,hs,hf,hc⟩ := inputs k hk
  exact ⟨s,hs,hf,hc.count hm (by omega)⟩

end
end Liouville
