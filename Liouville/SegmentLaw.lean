import Liouville.SegmentProduct
namespace Liouville.Interval
open Fit Finset Residues Filter Topology Subgrid
noncomputable section

def SegmentLaw (D : Catalog) (d : ℕ) :=
  ∀ c e : ℕ, ∀ K ε : ℝ, 0 < K → 0 < ε →
    ∃ B R : ℕ, ∀ Y N : ℕ, 0 < Y → R*Y^2 ≤ N →
      ∀ V : Vertex d → Row, (∀ A, segments (D.O c) K (V A) ∨ segments (D.O e) K (V A)) →
      ∃ bad : Finset ℕ, bad.card ≤ B ∧
      ∀ p : ℕ, p.Prime → p ≤ Y → p ∉ bad → ∀ t : Fin (d+1) → Fin p,
        |boxError t (segmentProduct (N := N) V)| ≤ ε*(N:ℝ)^(d+1)

theorem side_comparison {T M : ℕ} (hm : 0 < M) (ht : M ≤ T) :
    (cellSide T M:ℝ) ≤ 4*((T:ℝ)/M) := by
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  have h : cellSide T M * M ≤ 4*T := by
    rw [cellSide,add_mul]
    have := Nat.div_mul_le_self (2*T) M
    omega
  exact_mod_cast h

theorem SegmentLaw.cells {D : Catalog} {d : ℕ} {a b : ℝ} (h : SegmentLaw D d)
    (ha : 0 < a) (hm : MertensInput) : CellLaw D d a b := by
  intro i c e z ε he
  let L := Real.log 2 / 2
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl' : 0 < L := half_pos hl
  let K := |(z:ℝ)| + L⁻¹
  have hk : 0 < K := by unfold K; positivity
  let δ := ε/4^(d+1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨B,R,hs⟩ := h c e K δ hk hd
  refine ⟨B,1,1,R+1,one_pos,?_⟩
  filter_upwards [(Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (eventually_ge_atTop 1),
    (bandMass_limit hm ha).eventually (lt_mem_nhds (half_lt_self hl))] with x hx hz
  intro g w hg hw u v huv j f hsize hdir r
  let T := width a b (i+1) x
  let Y := strideCap a x
  let M := modulus u f
  have hy : 0 < Y := lt_of_lt_of_le one_pos (le_max_left 1 _)
  have hp : 0 < M := modulus_pos u f
  rw [Nat.div_one] at hsize
  have hmt : M ≤ T := by
    have h' : 1 ≤ T/M := le_trans (by change 0 < (R+1)*Y^2; positivity) hsize
    simpa using (Nat.le_div_iff_mul_le hp).mp h'
  have hn : R*Y^2 ≤ cellSide T M := by
    have h' : T/M ≤ 2*T/M := Nat.div_le_div_right (by omega)
    exact ((Nat.mul_le_mul_right _ (Nat.le_succ R)).trans hsize).trans
      (h'.trans (Nat.le_add_right _ _))
  let F := frame u f j hdir r
  let V := vertexRows u f g w z
  have hb : |(bandMass a x)⁻¹| ≤ K := by
    rw [abs_of_pos (inv_pos.mpr (hl'.trans hz))]
    exact (inv_anti₀ hl' hz.le).trans (le_add_of_nonneg_left (abs_nonneg _))
  have hv := vertex_segments u f hg hw (width_pos _ _ _ _) (width_pos _ _ _ _)
    (fun k => fits_prime ha hx b i k.val) (z := z)
    (le_add_of_nonneg_right (by positivity : 0 ≤ L⁻¹)) hb F
  obtain ⟨bad,hbad,hh⟩ := hs Y _ hy hn (F.rows V) hv
  refine ⟨bad,by rw [Reduction]; exact Or.inl hbad,fun l hgood => ?_⟩
  obtain ⟨t,ht⟩ := cell_reindex u f g w z j hdir r (prime_pos v l) (grid_coprime u f huv l)
  rw [ht,CellFrame.mask_eq]
  apply (hh _ (logBand_mem.mp l.val.property).1 (band_le_cap l.val) hgood t).trans
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (side_comparison hp hmt) (d+1)) hd.le).trans_eq
  unfold δ
  rw [mul_pow,← mul_assoc,div_mul_cancel₀ _ (by positivity)]

end
end Liouville.Interval
