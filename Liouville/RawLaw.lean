import Liouville.RawSlice
namespace Liouville.Interval
open Fit Finset Filter Topology Residues
noncomputable section

def RawLaw (D : Catalog) (d : ℕ) (a b : ℝ) :=
  ∀ i c e : ℕ, ∀ z : ℚ, ∀ ε : ℝ, 0 < ε →
    ∃ B n : ℕ, ∀ᶠ x : ℕ in atTop, ∀ g w, (D.O c).onTiles (width a b i x) g →
      (D.O e).onTiles (width a b (i+1) x) w →
      ∀ u v : Finset (Band a x), Disjoint u v →
        RawSlices u v g w z d (width a b (i+1) x) B n ε

theorem RawLaw.slices {D : Catalog} {d : ℕ} {a b : ℝ} (h : RawLaw D d a b)
    (ha : 0 < a) (hab : 9*a ≤ b) (hr : Room a b d) (hm : MertensInput) : SliceLaw D d a b := by
  intro i c e z η he
  let R := Real.log 2 / 2
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hr' : 0 < R := half_pos hl
  let K := |(z:ℝ)| + R⁻¹
  have hk : 0 ≤ K := by unfold K; positivity
  let C := volumeCost d + 2 * allowance d K
  have hc : 0 < C := by unfold C volumeCost allowance; positivity
  let δ := min (1/2) (η/C)
  have hd : 0 < δ := lt_min (by norm_num) (div_pos he hc)
  have hbudget : δ * volumeCost d + 2*δ*allowance d K ≤ η := by
    have h' := (le_div_iff₀ hc).mp (show δ ≤ η/C from min_le_right _ _)
    unfold C at h'
    linarith
  obtain ⟨B,n,hb⟩ := h i c e z δ hd
  refine ⟨B,n,?_⟩
  filter_upwards [hb,uniform_ratio ha hab hd (min_le_left _ _) d i,
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (eventually_ge_atTop 1),
    (bandMass_limit hm ha).eventually (lt_mem_nhds (half_lt_self hl))] with x hx hratio hx' hz
  intro g w hg hw u v huv j f
  obtain ⟨bad,hred,hraw⟩ := hx g w hg hw u v huv j f
  refine ⟨bad,hred,fun l hgood => ?_⟩
  have hcop : ∀ k : u, Nat.Coprime (prime u k) (prime v l) := by
    intro k
    apply (Nat.coprime_primes (logBand_mem.mp k.val.property).1
      (logBand_mem.mp l.val.property).1).mpr
    intro heq
    exact Finset.disjoint_left.mp huv k.property ((Subtype.ext heq : k.val = l.val).symm ▸ l.property)
  have hlen := size_room j (prime_pos v l) ((room_all u f.1 ha hx' hr (i+1)).2 l.val)
  apply le_trans _ (mul_le_mul_of_nonneg_left hbudget (sliceWeight_pos u f.1))
  apply raw_to_mean u f.1 g w z j (prime v l) f.2 hd.le (width_pos _ _ _ _)
    ((modulus_pos u f.1).trans_le hlen) _ (hratio j l.val) (hraw l hgood)
  apply slice_bound u f.1 g w z _ _ f.2 hcop hlen hk
  intro t choice
  cases choice with
  | none =>
    rw [atomValue,abs_mul,abs_neg]
    exact (mul_le_of_le_one_right (abs_nonneg _) (tiles_bound hw (width_pos _ _ _ _) _)).trans
      (le_add_of_nonneg_right (by positivity))
  | some l =>
    have hpos : 0 < bandMass a x := hr'.trans hz
    rw [atomValue,abs_mul,abs_neg,abs_of_pos (inv_pos.mpr hpos)]
    have hdiv : |liftDiv (prime u l) g t| ≤ 1 := by
      unfold liftDiv
      split
      · exact tiles_bound hg (width_pos _ _ _ _) _
      norm_num
    exact (mul_le_of_le_one_right (by positivity) hdiv).trans
      ((inv_anti₀ hr' hz.le).trans
        (le_add_of_nonneg_left (abs_nonneg _)))

end
end Liouville.Interval
