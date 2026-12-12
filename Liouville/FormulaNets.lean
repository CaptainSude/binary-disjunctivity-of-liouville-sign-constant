import Liouville.FormulaApprox
namespace Liouville.Generated
open Filter Windows Residues
noncomputable section

/-- Intermediate formulas need not be unit bounded. -/
def Cover (B : ℕ) (f : ℕ → ℝ) (ε : ℝ) :=
  ∃ N : ℕ, ∃ F : Fin N → Fin B → ℝ,
    (∀ t, ∃ r, ∀ i : Fin B, |f (t+i.val)-F r i| ≤ ε) ∧ Real.log N / B ≤ ε/2

variable {B : ℕ} {f h : ℕ → ℝ} {ε δ : ℝ}

theorem of_net (hn : NetAt B f ε) : Cover B f ε := by
  obtain ⟨N,F,_,he,hc⟩ := hn
  refine ⟨N,F,fun t => ?_,hc⟩
  obtain ⟨r,hr⟩ := he t
  exact ⟨r,fun i => by rw [abs_sub_comm]; exact hr i⟩

theorem Cover.unit (hn : Cover B f ε) (hb : ∀ t, |f t| ≤ 1) : NetAt B f ε := by
  obtain ⟨N,F,he,hc⟩ := hn
  refine ⟨N,fun r i => unitClip (F r i),fun _ _ => clip_bound _,fun t => ?_,hc⟩
  obtain ⟨r,hr⟩ := he t
  refine ⟨r,fun i => ?_⟩
  rw [abs_sub_comm,← clip_fixed (hb (t+i.val))]
  exact (clip_lip _ _).trans (hr i)

theorem Cover.unary (hn : Cover B f δ) (hd : δ ≤ ε) (p : ℝ → ℝ)
    (hp : ∀ x y, |x-y| ≤ δ → |p x-p y| ≤ ε) : Cover B (fun t => p (f t)) ε := by
  obtain ⟨N,F,he,hc⟩ := hn
  refine ⟨N,fun r i => p (F r i),fun t => ?_,by linarith⟩
  obtain ⟨r,hr⟩ := he t
  exact ⟨r,fun i => hp _ _ (hr i)⟩

theorem Cover.binary (hn : Cover B f δ) (hm : Cover B h δ) (hd : 2*δ ≤ ε)
    (p : ℝ → ℝ → ℝ) (hp : ∀ t x y, |f t-x| ≤ δ → |h t-y| ≤ δ →
      |p (f t) (h t)-p x y| ≤ ε) : Cover B (fun t => p (f t) (h t)) ε := by
  obtain ⟨N,F,he,hc⟩ := hn
  obtain ⟨M,G,hg,hk⟩ := hm
  have hN : (N:ℝ) ≠ 0 := by exact_mod_cast (Fin.pos (he 0).choose).ne'
  have hM : (M:ℝ) ≠ 0 := by exact_mod_cast (Fin.pos (hg 0).choose).ne'
  let e := Fintype.equivFin (Fin N × Fin M)
  refine ⟨_,fun r i => p (F (e.symm r).1 i) (G (e.symm r).2 i),fun t => ?_,?_⟩
  · obtain ⟨r,hr⟩ := he t
    obtain ⟨s,hs⟩ := hg t
    refine ⟨e (r,s),fun i => ?_⟩
    simp only [Equiv.symm_apply_apply]
    exact hp _ _ _ (hr i) (hs i)
  · simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Real.log_mul hN hM,add_div]
    linarith

variable {a : ℝ} {X : ℕ → ℕ}

def Covers (a : ℝ) (X : ℕ → ℕ) (f : Rows) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    ∀ d : ℕ, d = 1 ∨ (∃ i : Band a (X n), d = i.val) →
      Cover (blockLen a (X n)) (fun t => f n (d*t)) ε

theorem covers_atom {x : Rows} (hs : ShortBlocks a X x) (ht : StrideBlocks a X x) :
    Covers a X x := by
  intro ε he
  filter_upwards [hs ε he,ht ε he] with n hn hm
  rintro d (rfl|⟨i,rfl⟩)
  · simpa using of_net hn
  · exact of_net (hm i)

theorem covers_eval (g : ℕ → Rows) (hg : ∀ i, Bounded (g i) 1)
    (hc : ∀ i, Covers a X (g i)) (u : Formula ℝ) : Covers a X (eval g id u) := by
  induction u with
  | atom i => exact hc i
  | cut _ hu =>
    intro ε he
    filter_upwards [hu ε he] with n hn
    exact fun d hd => (hn d hd).unary le_rfl unitClip (fun x y h => (clip_lip x y).trans h)
  | scale r _ hu =>
    intro ε he
    let δ := ε/(|r|+1)
    have hd : 0 < δ := by unfold δ; positivity
    have hδ : δ*(|r|+1) = ε := div_mul_cancel₀ _ (by positivity)
    have hr := mul_nonneg hd.le (abs_nonneg r)
    filter_upwards [hu δ hd] with n hn
    intro d h
    apply (hn d h).unary (show δ ≤ ε by linarith) (fun x => r*x)
    intro x y hxy
    rw [← mul_sub,abs_mul]
    linarith [mul_le_mul_of_nonneg_left hxy (abs_nonneg r)]
  | add _ _ hu hv =>
    intro ε he
    filter_upwards [hu (ε/2) (by positivity),hv (ε/2) (by positivity)] with n hn hm
    intro d h
    apply (hn d h).binary (hm d h) (show 2*(ε/2) ≤ ε by linarith) (· + ·)
    intro t x y h₁ h₂
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))
  | mul u v hu hv =>
    intro ε he
    obtain ⟨A,ha,h₁⟩ := bounded g hg (show eval g id u ∈ space g from ⟨u,rfl⟩)
    obtain ⟨C,hb,h₂⟩ := bounded g hg (show eval g id v ∈ space g from ⟨v,rfl⟩)
    obtain ⟨δ,hd,hp⟩ := product_tolerance ha.le hb.le he
    let η := min δ (ε/2)
    have hh : 0 < η := by unfold η; positivity
    have hη : η ≤ δ := min_le_left _ _
    filter_upwards [hu η hh,hv η hh] with n hn hm
    intro d h
    apply (hn d h).binary (hm d h) (show 2*η ≤ ε by
      linarith [show η ≤ ε/2 from min_le_right _ _]) (· * ·)
    intro t x y hx hy
    exact hp _ _ _ _ (h₁ n _) (h₂ n _) (hx.trans hη) (hy.trans hη)

end
end Liouville.Generated
