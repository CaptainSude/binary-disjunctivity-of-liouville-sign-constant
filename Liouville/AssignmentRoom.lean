import Liouville.AssignmentSupport
namespace Liouville.Interval
open Fit Finset Residues
noncomputable section
variable {x d T : ℕ} {a b : ℝ} (s : Finset (Band a x)) (f : Assignment s d)

def Room (a b : ℝ) (d : ℕ) := a * 8 * ((2:ℕ)^d + 1 : ℕ) ≤ b

theorem modulus_room (ha : 0 < a) (hx : 1 ≤ Real.log x)
    (hr : Room a b d) :
    (modulus s f:ℝ) * radius a x ^ 8 ≤ radius b x := by
  have hs : (primesOf s f).card ≤ 2^d := by
    apply card_image_le.trans
    have h : (used s f).image some ⊆ univ.image f := by
      intro o ho
      obtain ⟨l,hl,rfl⟩ := mem_image.mp ho
      exact (mem_filter.mp hl).2
    rw [← card_image_of_injective _ (Option.some_injective _)]
    exact (card_le_card h).trans (by simpa using card_image_le (s := univ) (f := f))
  have h1 : 1 ≤ radius a x := Real.one_le_rpow hx ha.le
  have hb : (modulus s f:ℝ) ≤ (radius a x ^ 8)^(2^d) := by
    rw [modulus,Nat.cast_prod]
    apply (prod_le_prod (fun q _ => Nat.cast_nonneg (α := ℝ) q)
      (g := fun _ => radius a x ^ 8) ?_).trans
    · rw [prod_const]
      exact pow_le_pow_right₀ (one_le_pow₀ h1) hs
    intro q hq
    obtain ⟨l,rfl,_⟩ := assigned s f q hq
    exact (logBand_mem.mp l.val.property).2.2
  apply (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ radius a x ^ 8)).trans
  rw [← pow_succ]
  unfold radius
  have hn : 0 ≤ Real.log x := by linarith
  rw [← Real.rpow_mul_natCast hn,← Real.rpow_mul_natCast hn]
  apply Real.rpow_le_rpow_of_exponent_le hx
  norm_num only [Nat.cast_ofNat]
  exact hr

theorem room_all (ha : 0 < a) (hx : 1 ≤ Real.log x)
    (hr : Room a b d) (i : ℕ) : modulus s f ≤ width a b i x ∧
      ∀ p : Band a x, modulus s f * p.val ≤ width a b i x := by
  have h := modulus_room s f ha hx hr
  have h1 : 1 ≤ radius a x := Real.one_le_rpow hx ha.le
  constructor
  · apply le_trans _ (width_base a b i x)
    exact Nat.le_floor ((le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ h1)).trans h)
  intro p
  apply le_trans _ (width_base a b i x)
  apply Nat.le_floor
  rw [Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_left (logBand_mem.mp p.property).2.2 (Nat.cast_nonneg _)).trans h

theorem size_room {p M : ℕ} (j : Index x T) (hp : 0 < p) (h : M*p ≤ T) :
    M ≤ size j p := by
  unfold size offset
  apply Nat.le_sub_of_add_le
  rw [Nat.le_div_iff_mul_le hp,add_mul,add_comm]
  exact Nat.add_le_add (Nat.div_mul_le_self _ _) h

theorem tiles_bound {O : OrbitClass} {g : Row} (h : O.onTiles T g) (ht : 0 < T) (n : ℕ) :
    |g n| ≤ 1 := by
  obtain ⟨u,hu,he⟩ := h (n/T)
  have h' := he (n%T) (Nat.mod_lt n ht)
  rw [Nat.div_add_mod' n T] at h'
  rw [h']
  exact O.bounded _ hu _

open Filter Topology

def RegularLaw (D : Catalog) (d : ℕ) (a b : ℝ) :=
  ∀ i c e : ℕ, ∀ z : ℚ, ∀ η : ℝ, 0 < η →
    ∃ B n : ℕ, ∀ᶠ x : ℕ in atTop, ∀ g w, (D.O c).onTiles (width a b i x) g →
        (D.O e).onTiles (width a b (i+1) x) w →
        ∀ u v : Finset (Band a x), Disjoint u v →
          Regular u v g w z d (width a b (i+1) x) B n η

theorem RegularLaw.assignments {D : Catalog} (h : RegularLaw D d a b)
    (ha : 0 < a) (hr : Room a b d) (hm : MertensInput) : AssignmentLaw D d a b := by
  intro i c e z η he
  obtain ⟨B,n,hb⟩ := h i c e z η he
  let R := Real.log 2 / 2
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hr' : 0 < R := half_pos hl
  let K := |(z:ℝ)| + R⁻¹
  have hk : 0 ≤ K := by unfold K; positivity
  refine ⟨B,n,2 * allowance d K,by unfold allowance; positivity,?_⟩
  filter_upwards [hb,(Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually (eventually_ge_atTop 1),
    (bandMass_limit hm ha).eventually (lt_mem_nhds (half_lt_self hl))] with x hx hx' hz
  intro g w hg hw u v huv
  apply regular_parts u (hx g w hg hw u v huv) huv
    (fun f => (room_all u f ha hx' hr (i+1)).1)
    (fun j l f => size_room j (prime_pos v l) ((room_all u f ha hx' hr (i+1)).2 l.val)) he.le hk
  intro t l
  cases l with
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
