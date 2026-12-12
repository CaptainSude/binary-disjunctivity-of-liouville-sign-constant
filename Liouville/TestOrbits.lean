import Liouville.TableCover
namespace Liouville.Residues.Cyclic
open Finset Filter Topology
noncomputable section

def FitsTests (O : OrbitClass) (T : ℕ) (allowed : (ℕ → Bool) → Prop) (δ : ℝ) :=
  ∀ b, (allowed b ∨ b = fun _ => false) → ∃ g ∈ O.family,
    ∑ i ∈ range T, |bitReal (b i) - g i| ≤ T*δ

def TestOrbits : TestClass := fun allowed =>
  ∀ δ : ℝ, 0 < δ → ∃ O : OrbitClass, ∀ᶠ T in atTop, FitsTests O T (allowed T) δ

theorem TestOrbits.real {allowed} (h : TestOrbits allowed) : RealCovers allowed := by
  intro δ hd
  obtain ⟨O,ho⟩ := h δ hd
  refine ⟨fun _ f => f ∈ O.family,ho,?_⟩
  intro z hz
  obtain ⟨C,hC,hnet⟩ := O.nets (1/4) (by norm_num)
  have hl := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Real.isLittleO_log_id_atTop.def (by positivity : 0 < z/C))
  filter_upwards [hnet,hl] with B hB hb
  obtain ⟨N,hN,hn,net,_,hc⟩ := hB
  refine ⟨N,hN,hn.trans ?_,net,Eventually.of_forall fun T g hg a _ => ?_⟩
  · simp only [id_eq,Real.norm_eq_abs,Nat.abs_cast] at hb
    apply (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hb) hC.le).trans_eq
    field_simp
  · simpa using hc _ (O.progression g hg a 1 one_pos)

variable {k W M : ℕ} {γ δ : ℝ} {D : TileScale k W γ}

theorem Family.signed_fit (R : Family D) (O : OrbitClass)
    (h : Nonempty (InverseAt D M R.c (R.allowed (D.B*M)))) (hm : 0 < M)
    {A : ℕ → ℝ} (ha : ∀ i, A i ∈ Set.Icc (0:ℝ) 1)
    (fits : FitsTests O (D.B*M) (R.allowed (D.B*M)) δ) (x j : ℕ) (τ : ℝ) :
    ∃ g ∈ (O.tables R.depth).family,
      ∑ a ∈ range (D.B*M),
        |readMark (forecast τ (R.projected x M A (x+1+D.B*M*j+a))) - g a| ≤
          (D.B*M:ℕ)*(2*R.depth*δ) := by
  let T := D.B*M
  let s := R.cuts x M A j
  have hg := R.tests_good h hm (A := onTile A x T j) (fun _ => ha _)
  have hs : s.length ≤ R.depth := hg.1
  have hf (i : Fin R.depth) : ∃ g ∈ O.family,
      ∑ a ∈ range T, |bitReal (bitAt s i a) - g a| ≤ T*δ :=
    fits _ ((bitAt_mem s i).imp (fun hb => hg.2.1 _ hb) id)
  choose v hv hv' using hf
  let F := fun a => forecast τ (project T s (onTile A x T j) a)
  obtain ⟨tab,ht⟩ := table_exists hs (f := F) (fun i l he =>
    congrArg (forecast τ) (project_respects T s _ i l he))
  refine ⟨fun a => realTable tab (fun i => v i a),⟨tab,v,hv,rfl⟩,?_⟩
  have hsum : (∑ a ∈ range T, 2*gap (corner (bits R.depth s a)) (fun i => v i a)) ≤
      (T:ℝ)*(2*R.depth*δ) := by
    unfold gap corner bits
    rw [← mul_sum,sum_comm]
    have hb := sum_le_sum (s := univ) (fun i _ => hv' i)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hb
    linarith
  apply le_trans _ hsum
  apply sum_le_sum
  intro a ha'
  have he : forecast τ (R.projected x M A (x+1+T*j+a)) = tab (bits R.depth s a) := by
    rw [ht]
    exact congrArg (forecast τ) (assembled_read x (R.cuts x M A) A j (mem_range.mp ha'))
  rw [he]
  exact table_error _ _ _

end
end Liouville.Residues.Cyclic
