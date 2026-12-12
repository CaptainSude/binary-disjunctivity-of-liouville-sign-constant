import Liouville.CellCoordinates
namespace Liouville.Interval.CellFrame
noncomputable section
variable {d T M : ℕ} (F : CellFrame d T M)

def matchesCell (b : Box d T) :=
  (origin 1 F.start b:ℤ) % M = F.r.val ∧
    ∀ i, (b.val.2 i).val % M = (F.h i).val

theorem matches_cube (n : CellPoint d T M) (hn : F.inside n) :
    F.matchesCell (F.cube n hn) := by
  unfold matchesCell
  rw [F.cube_base n hn]
  exact ⟨expand_mod _ _ _,fun i => expand_mod (-(T:ℤ)) (F.h i) (n i.succ).val⟩

theorem cube_inj {m n : CellPoint d T M} {hm : F.inside m} {hn : F.inside n}
    (he : F.cube m hm = F.cube n hn) : m = n := by
  obtain ⟨hx,hh⟩ := pack_inj he
  funext i
  cases i using Fin.cases with
  | zero => exact Fin.ext (expand_inj _ F.r (sub_left_inj.mp (sub_left_inj.mp hx)))
  | succ i => exact Fin.ext (expand_inj _ (F.h i) (congrFun hh i))

theorem cube_surj (b : Box d T) (hb : F.matchesCell b) :
    ∃ n : CellPoint d T M, ∃ hn : F.inside n, F.cube n hn = b := by
  have hor : (origin 1 F.start b:ℤ) = F.start + (b.val.1.val:ℤ) + 1 := by
    simp [origin]
  obtain ⟨t,ht⟩ := expand_exists (lo := F.start) (z := origin 1 F.start b) (T := T) F.r (by omega) (by omega) hb.1
  have hd (i : Fin d) : ∃ l : Fin (cellSide T M),
      expandCoord (-(T:ℤ)) (F.h i) l.val = (b.val.2 i).val :=
    expand_exists _ (b.val.2 i).property.1 (by have := (b.val.2 i).property.2; omega) (hb.2 i)
  choose l hl using hd
  let n : CellPoint d T M := Fin.cases t l
  have he : F.base n = (origin 1 F.start b:ℤ) := ht
  have hs (i : Fin d) : F.step n i = (b.val.2 i).val := by simpa [step,n] using hl i
  have hv : F.inside n := by
    intro A
    have h := physical_vertex 1 F.start b A
    simp only [Nat.cast_one,one_mul] at h
    unfold site linearTerm
    simp_rw [he,hs,← h]
    omega
  refine ⟨n,hv,Subtype.ext (Prod.ext (Fin.ext ?_) (funext fun i => Subtype.ext (hs i)))⟩
  change (F.base n - F.start - 1).toNat = _
  omega

theorem grid_digit {p : ℕ} (hp : 0 < p) (hc : Nat.Coprime p M) (lo : ℤ) (r : Fin M) :
    ∃ t : Fin p, ∀ n : ℕ, ((p:ℤ) ∣ expandCoord lo r n) ↔ n % p = t.val := by
  obtain ⟨a,b,he⟩ := hc.isCoprime
  let z := -b * anchor lo r
  refine ⟨remDigit hp z,fun n => ?_⟩
  have hz : (p:ℤ) ∣ anchor lo r + M*z := by
    refine ⟨a * anchor lo r,?_⟩
    unfold z
    linarith only [congrArg (fun x : ℤ => x * anchor lo r) he]
  have hm : ((p:ℤ) ∣ expandCoord lo r n) ↔ (n:ℤ) ≡ z [ZMOD p] := by
    rw [Int.modEq_iff_dvd,expandCoord]
    constructor
    · intro h
      apply hc.isCoprime.dvd_of_dvd_mul_left
      rw [mul_sub,← add_sub_add_left_eq_sub _ _ (anchor lo r)]
      exact dvd_sub hz h
    intro h
    have hh := dvd_sub hz (dvd_mul_of_dvd_right h (M:ℤ))
    rwa [mul_sub,add_sub_assoc,sub_sub_cancel] at hh
  rw [hm,← Int.ofNat_inj,Int.natCast_emod,digit_cast]
  rfl

theorem grid_vector {p : ℕ} (hp : 0 < p) (hc : Nat.Coprime p M) :
    ∃ t : Fin (d+1) → Fin p, ∀ n : CellPoint d T M,
      ((p:ℤ) ∣ F.base n ∧ ∀ i, (p:ℤ) ∣ F.step n i) ↔
      ∀ i, (n i).val % p = (t i).val := by
  obtain ⟨u,hu⟩ := grid_digit hp hc F.start F.r
  choose v hv using fun i => grid_digit hp hc (-(T:ℤ)) (F.h i)
  refine ⟨Fin.cases u v,fun n => ?_⟩
  constructor
  · rintro ⟨h,k⟩ i
    cases i using Fin.cases with
    | zero => exact (hu _).mp h
    | succ i => simpa using (hv i _).mp (k i)
  intro h
  exact ⟨(hu _).mpr (h 0),fun i => (hv i _).mpr (by simpa using h i.succ)⟩

end
end Liouville.Interval.CellFrame
