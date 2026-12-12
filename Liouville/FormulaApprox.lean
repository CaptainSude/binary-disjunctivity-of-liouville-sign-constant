import Liouville.ArrayFormula
namespace Liouville.Generated
open Windows
noncomputable section

theorem product_tolerance {A B ε : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u v w z : ℝ, |u| ≤ A → |v| ≤ B →
      |u-w| ≤ δ → |v-z| ≤ δ → |u*v-w*z| ≤ ε := by
  let δ := min 1 (ε/(A+B+1))
  have hd : 0 < δ := by unfold δ; positivity
  have h₁ : δ ≤ 1 := min_le_left _ _
  have h₂ : δ*(A+B+1) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨δ,hd,?_⟩
  intro u v w z hu hv hw hz
  have h : |w| ≤ A+1 := by
    have h' := abs_sub_abs_le_abs_sub w u
    rw [abs_sub_comm] at h'
    linarith
  rw [show u*v-w*z = (u-w)*v+w*(v-z) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  linarith [mul_le_mul hw hv (abs_nonneg _) hd.le,
    mul_le_mul h hz (abs_nonneg _) (by positivity : 0 ≤ A+1)]

variable (g : ℕ → Rows)
def rational := eval g (fun q : ℚ => (q : ℝ))

theorem approximate (hg : ∀ i, Bounded (g i) 1) (u : Formula ℝ) :
    ∀ ε : ℝ, 0 < ε → ∃ v : Formula ℚ, ∀ n t, |eval g id u n t - rational g v n t| ≤ ε := by
  induction u with
  | atom i =>
    intro ε he
    exact ⟨.atom i,fun n t => by simp [rational,eval,he.le]⟩
  | add _ _ hu hv =>
    intro ε he
    obtain ⟨w,hw⟩ := hu (ε/2) (by positivity)
    obtain ⟨z,hz⟩ := hv (ε/2) (by positivity)
    refine ⟨.add w z,fun n t => ?_⟩
    simp only [rational,eval,Pi.add_apply] at *
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans ((add_le_add (hw n t) (hz n t)).trans_eq (by ring))
  | mul u v hu hv =>
    intro ε he
    obtain ⟨A,ha,ha'⟩ := bounded g hg (show eval g id u ∈ space g from ⟨u,rfl⟩)
    obtain ⟨B,hb,hb'⟩ := bounded g hg (show eval g id v ∈ space g from ⟨v,rfl⟩)
    obtain ⟨δ,hd,h⟩ := product_tolerance ha.le hb.le he
    obtain ⟨w,hw⟩ := hu δ hd
    obtain ⟨z,hz⟩ := hv δ hd
    exact ⟨.mul w z,fun n t => h _ _ _ _ (ha' n t) (hb' n t) (hw n t) (hz n t)⟩
  | scale r u hu =>
    intro ε he
    obtain ⟨A,ha,ha'⟩ := bounded g hg (show eval g id u ∈ space g from ⟨u,rfl⟩)
    obtain ⟨δ,hd,h⟩ := product_tolerance (abs_nonneg r) ha.le he
    obtain ⟨q,h₁,h₂⟩ := exists_rat_btwn (show r < r+δ by linarith)
    obtain ⟨w,hw⟩ := hu δ hd
    have hq : |r-(q:ℝ)| ≤ δ := abs_le.mpr ⟨by linarith,by linarith⟩
    exact ⟨.scale q w,fun n t => h _ _ _ _ le_rfl (ha' n t) hq (hw n t)⟩
  | cut _ hu =>
    intro ε he
    obtain ⟨v,hv⟩ := hu ε he
    exact ⟨.cut v,fun n t => (clip_lip _ _).trans (hv n t)⟩

instance : Nonempty (Formula ℚ) := ⟨.atom 0⟩

def enumerate := (exists_surjective_nat (Formula ℚ)).choose

def seq (i : ℕ) : space g := ⟨_,clip_mem g (rational_mem g (enumerate i))⟩

theorem seq_mem (i : ℕ) : seq g i ∈ ball g := fun _ _ => clip_bound _

theorem uniform (hg : ∀ i, Bounded (g i) 1) (x : space g) (hx : x ∈ ball g)
    (ε : ℝ) (he : 0 < ε) : ∃ i, ∀ n t, |x.val n t - (seq g i).val n t| ≤ ε := by
  obtain ⟨u,hu⟩ := x.property
  obtain ⟨v,hv⟩ := approximate g hg u ε he
  obtain ⟨i,hi⟩ := (exists_surjective_nat (Formula ℚ)).choose_spec v
  change enumerate i = v at hi
  refine ⟨i,fun n t => ?_⟩
  change |x.val n t - unitClip (rational g (enumerate i) n t)| ≤ ε
  rw [hi,← clip_fixed (hx n t)]
  apply (clip_lip _ _).trans
  rw [← hu]
  exact hv n t

end
end Liouville.Generated
