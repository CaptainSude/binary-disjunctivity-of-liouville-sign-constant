import Liouville.BandRoute
import Liouville.SamplePlan
namespace Liouville.Interval
open Filter Fit Residues
noncomputable section

structure BlockModel (a : ℝ) (X : ℕ → ℕ) (v w : ℕ → ℕ → Row) where
  m : ℕ
  tests : ℕ → ℕ → ℕ → Set Row
  S : ∀ i, Scheme X (tests i) m
  nested : NestedLaw S
  b : ℝ
  room : ReindexRoom a b 0
  localData : ∀ l : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ j ≥ i, ∀ h η N,
    ∃ (d J : ℕ) (A : ReturnSampler 0) (B : ReturnSampler d), 0 < J ∧
      ∀ᶠ n in atTop, ∀ f, Reach (insert (w j n) (tests i h n)) η N f →
        Nonempty (BandRoute a b (X n) i f (v i n) (v l n)
          (tolerance l) C m ((S i).tiles n) A B J)

variable {a : ℝ} {X : ℕ → ℕ} {v w : ℕ → ℕ → Row}

theorem BlockModel.move (P : BlockModel a X v w) (hm : MertensInput) (ha : 0 < a)
    (l : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ i, ∀ j ≥ i, ∀ h η N, ∀ᶠ n in atTop, ∀ f,
    Reach (insert (w j n) (P.tests i h n)) η N f →
    Nonempty (Transport (bandPrimes (radius a (X n))) (X n) (X n^2) (2*(i+1)) f
      (v i n) (v l n) (tolerance i) (tolerance l) K P.m ((P.S i).tiles n)) := by
  obtain ⟨C,hc,hp⟩ := P.localData l
  refine ⟨2*C,by positivity,?_⟩
  intro i j hj h η N
  obtain ⟨d,J,A,B,hJ,hf⟩ := hp i j hj h η N
  have hx := P.nested.grows
  let F := logFamily hm ha hx
  have ht : 0 < tolerance i/12 := div_pos (tolerance_pos i) (by norm_num)
  obtain ⟨R,hr⟩ := A.ready F ht
  obtain ⟨H,hh⟩ := B.ready F (pow_pos ht P.m)
  filter_upwards [hr,hh,hf,hx.eventually (base_long ha P.room J R),
    hx.eventually (return_long ha P.room J H),hx.eventually (cap_fifth ha),
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hx)).eventually
      (eventually_ge_atTop 1)] with n hn hn' hfit hR hH hcap hlog
  intro f hf'
  obtain ⟨Z⟩ := hfit f hf'
  exact ⟨Route.transport (F := F) (n := n) (Z.route ha hlog hJ hcap hR hH)
    (P.S i).order (tolerance_pos l) hc hn hn'⟩

end
end Liouville.Interval
