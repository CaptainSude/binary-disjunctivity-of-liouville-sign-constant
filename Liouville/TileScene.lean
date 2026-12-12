import Liouville.TileInput

namespace Liouville.Tile
open Filter Finset Tower Collision Polynomial
noncomputable section
variable {I G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
  {M : Model P Γ} {A : M.Sequence I} {C : Coeff.Chart M}
  {b k d m : ℕ} {E : ℕ → Finset I} {R : ℕ → ℕ}

namespace SceneInput

/-- Evaluate a reduced edge law. The right correction contributes only
its constant coefficient. -/
theorem reduced {x r : Fin b → Coeff.Field ℝ} {l f : Fin b → Coeff.Field I}
    (hr : Coeff.Reduced A E R d m x r l f) (u : Fin b) :
    ∀ᶠ i in atTop, ∀ e ∈ E i,
      let p := Coeff.adjusted A f r u i e
      Coeff.Near m 0 (p.coeff 0) ∧ ∀ t : ℝ,
        p.eval t = p.coeff 0 ∧
        ((x-r) u i ((A.D i).src e)).eval ((A.D i).q e*t) =
          p.coeff 0 + (l u i e).eval t +
            ((x-r) u i ((A.D i).dst e)).eval ((A.D i).p e*t) := by
  filter_upwards [hr.constant u,hr.fixed u 0,hr.law u] with i hd hf hl e he
  refine ⟨hf e he,?_⟩
  intro t
  have hp := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (hd e he))
  have hc : (Coeff.adjusted A f r u i e).eval t =
      (Coeff.adjusted A f r u i e).coeff 0 := by
    exact (congrArg (eval t) hp).trans eval_C
  refine ⟨hc,?_⟩
  have h := congrArg (eval t) (hl e he)
  change eval t ((((x-r) u i ((A.D i).src e)).comp
      (Polynomial.C ((A.D i).q e:ℝ)*X)) -
    (((x-r) u i ((A.D i).dst e)).comp (Polynomial.C ((A.D i).p e:ℝ)*X))) =
    eval t (Coeff.adjusted A f r u i e + l u i e) at h
  simp only [eval_sub,eval_comp,eval_mul,eval_C,eval_X,eval_add,hc] at h
  exact sub_eq_iff_eq_add.mp h

theorem horizontal (D : Coeff.Normalized A C) :
    ∀ᶠ i in atTop, ∀ e ∈ D.U i, ∃ g : Vec M.h,
      (∀ j, Coeff.Near D.b 0 (g j)) ∧ ∀ t : ℝ,
      values (Coeff.adjusted A D.F.x D.r) i e t = g ∧
      values (D.X.x-D.r) i ((A.D i).src e) ((A.D i).q e*t) =
        values D.L.x i e t +
        values (D.X.x-D.r) i ((A.D i).dst e) ((A.D i).p e*t) + g := by
  filter_upwards [eventually_all.mpr (reduced D.horizontal)] with i hi e he
  let g : Vec M.h := fun j => (Coeff.adjusted A D.F.x D.r j i e).coeff 0
  refine ⟨g,fun j => (hi j e he).1,?_⟩
  intro t
  refine ⟨funext (fun j => ((hi j e he).2 t).1),?_⟩
  funext j
  simp only [values,Pi.add_apply,g]
  exact (((hi j e he).2 t).2).trans (by ring)

theorem cross_eval {J : Fin b → Fin b → ℤ} {H : Fin b → Fin b → ℝ}
    (hh : ∀ i j, H i j = (J i j:ℝ)/2)
    (x y : Fin b → Coeff.Field I) (i : ℕ) (e : I) (t : ℝ) :
    (Coeff.crossTerm H x y i e).eval t =
      bracket J (values x i e t) (values y i e t) / 2 := by
  simp only [Coeff.crossTerm,Coeff.numberField,Pi.mul_apply,sum_apply,eval_finset_sum,
    eval_mul,eval_C,hh,bracket,form,liftZ,dotProduct,values,mul_sum,sum_div]
  apply sum_congr rfl
  intro u _
  apply sum_congr rfl
  intro v _
  ring

theorem central_eval {J : Fin b → Fin b → ℤ} {H : Fin k → Fin b → Fin b → ℝ}
    (u : Fin k) (hh : ∀ i j, H u i j = (J i j:ℝ)/2)
    (A : M.Sequence I) (x : Fin b → Coeff.Field ℝ) (l g : Fin b → Coeff.Field I)
    (z : Fin k → Coeff.Field I) (i : ℕ) (e : I) (t : ℝ) :
    (Coeff.centralError A H x l g z u i e).eval t =
      let a := values l i e t
      let v := values x i ((A.D i).dst e) ((A.D i).p e*t)
      (z u i e).eval t + bracket J a v/2 + bracket J (a+v) (values g i e t)/2 := by
  have hd : values (Coeff.dst A ∘ x) i e t =
      values x i ((A.D i).dst e) ((A.D i).p e*t) := by
    funext j
    change ((x j i ((A.D i).dst e)).comp (Polynomial.C ((A.D i).p e:ℝ)*X)).eval t = _
    rw [eval_comp,eval_mul,eval_C,eval_X]
    rfl
  have ha : values (l + Coeff.dst A ∘ x) i e t =
      values l i e t + values (Coeff.dst A ∘ x) i e t := by
    funext j
    exact eval_add
  simp only [Coeff.centralError,Pi.add_apply,eval_add,cross_eval hh,ha,hd]

theorem width (D : Coeff.Normalized A C) :
    ∀ᶠ i in atTop, 0 < D.D.width i ∧ D.D.width i ≤ 2*D.D.R i := by
  filter_upwards [D.D.width_bounds] with i hi
  have hR : 1 ≤ (D.D.R i:ℝ) := by exact_mod_cast hi.1
  have hW : D.D.width i < (D.D.R i:ℝ)+1 := Nat.lt_floor_add_one _
  exact ⟨zero_lt_one.trans_le (hR.trans hi.2),by linarith only [hR,hW]⟩

theorem bounded (D : Coeff.Normalized A C) (z : Coeff.Field I)
    (hd : Coeff.Level D.D.E M.N z)
    (hb : ∀ᶠ i in atTop, ∀ e ∈ D.D.E i, ∀ t : ℝ,
      |(A.D i).q e*t/D.D.width i - (A.D i).src e| ≤ 1 → |(z i e).eval t| ≤ A.ε) :
    Bounded A D.U D.D.width M.N D.L.x z := by
  have hl : ∀ᶠ i in atTop, ∀ j, ∀ e ∈ D.D.E i, (D.L.x j i e).natDegree ≤ M.N :=
    eventually_all.mpr D.L.hx
  filter_upwards [D.sub,hl,hd,D.D.net,D.L.hor,hb] with i hs hl hd hn hh hb e he
  have hu := hs he
  refine ⟨fun j => hl j e hu,hd e hu,?_⟩
  intro t ht
  refine ⟨?_,hb e hu t ht⟩
  intro j
  rw [hh e hu t j,M.project.horizontal]
  exact hn e hu t ht _

theorem law (D : Coeff.Normalized A C) (v : Fin M.z) (J : Fin M.h → Fin M.h → ℤ)
    (hh : ∀ i j, C.J v i j = (J i j:ℝ)/2) :
    Law A D.U J D.b (D.X.x-D.r) ((Coeff.vertical C.J D.X.x D.r D.X.z - D.s) v)
      D.L.x (D.L.z v) := by
  filter_upwards [horizontal D,reduced D.central v] with i hx hz e he
  obtain ⟨g,hg,ht⟩ := hx e he
  let c := (Coeff.adjusted A (Coeff.transported A C.J D.r D.F.x D.F.z) D.s v i e).coeff 0
  refine ⟨g,c,hg,?_⟩
  intro t
  obtain ⟨heq,hu⟩ := ht t
  refine ⟨hu,?_⟩
  have hc := ((hz e he).2 t).2
  rw [central_eval v hh] at hc
  dsimp only at hc ⊢
  rw [heq] at hc
  exact hc.trans (by unfold c; ring)

theorem no_bracket (x y : Vec b) : bracket 0 x y = 0 := by
  simp [bracket,dotProduct,form,liftZ]

theorem flat_law (D : Coeff.Normalized A C) :
    Law A D.U 0 D.b (D.X.x-D.r) 0 D.L.x 0 := by
  filter_upwards [horizontal D] with i hx e he
  obtain ⟨g,hg,ht⟩ := hx e he
  refine ⟨g,0,hg,?_⟩
  intro t
  refine ⟨(ht t).2,?_⟩
  simp only [no_bracket,Pi.zero_apply,eval_zero,zero_div,add_zero]

end SceneInput

/-- The normalized horizontal coordinates and one central coordinate
give a scene with the original left error and constant right offsets. -/
theorem scene (D : Coeff.Normalized A C) (v : Fin M.z) (J : Fin M.h → Fin M.h → ℤ)
    (hJ : Skew J) (hh : ∀ i j, C.J v i j = (J i j:ℝ)/2) :
    Scene A D.U D.D.width D.D.R M.N J (D.X.x-D.r)
      ((Coeff.vertical C.J D.X.x D.r D.X.z - D.s) v) := by
  refine ⟨⟨D.δ,D.many⟩,D.D.large,SceneInput.width D,D.horizontal.degree,D.horizontal.bound,
    D.central.degree v,D.central.bound v,hJ,D.b,D.L.x,D.L.z v,D.horizontal.den,
    SceneInput.law D v J hh,SceneInput.bounded D _ (D.L.hz v) ?_⟩
  filter_upwards [D.D.net,D.L.ver] with i hn hv e he t ht
  rw [hv e he t v,M.project.vertical]
  exact hn e he t ht _

/-- Forgetting the central coordinate requires no assumption on the chart. -/
theorem flat_scene (D : Coeff.Normalized A C) :
    Scene A D.U D.D.width D.D.R M.N 0 (D.X.x-D.r) 0 := by
  refine ⟨⟨D.δ,D.many⟩,D.D.large,SceneInput.width D,D.horizontal.degree,D.horizontal.bound,
    Coeff.Level.zero,?_,?_,D.b,D.L.x,0,D.horizontal.den,SceneInput.flat_law D,
    SceneInput.bounded D _ Coeff.Level.zero ?_⟩
  · intro j
    simpa only [Coeff.atOrd,Pi.zero_apply,coeff_zero] using
      Coeff.Small.zero (Y:=A.Y) (R:=D.D.R) (V:=Coeff.ends A D.U) (j:=j)
  · intro x y
    simp only [SceneInput.no_bracket,neg_zero]
  filter_upwards with i e _ t _
  simpa using A.ep

end
end Liouville.Tile
