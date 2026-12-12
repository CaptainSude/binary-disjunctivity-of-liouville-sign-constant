import Liouville.CharacterMenu
namespace Liouville.Subgrid
noncomputable section
variable {G H E : Type} [Group G] [Group H] [AddCommGroup E] [Module ℝ E]
    {k : ℕ} {S : System k G} {T : System k H} [TopologicalSpace G] [ContinuousMul G]
    {P : Layers S} {Q : Layers T} {logCoord : G → E} {ι : H →* G}

theorem Embedded.cleared {D : Direction H} (h : Embedded P Q logCoord ι)
    (hl : LinearCharacter logCoord ι D) (hz : ∀ x ∈ T.lattice, ∃ z : ℤ, D.χ x = z)
    (ht : Continuous (fun t => ι (D.line t))) (d m : ℕ) :
    let D' := D.scaleBy (clearing k d) (zero_lt_one.trans_le (clearing_ge k d))
    Embedded P (Q.lower D' (m*multiplier k d)) logCoord (restrictedMap ι D') ∧
    LinearCharacter logCoord ι D' := by
  intro D'
  have hlin : LinearCharacter logCoord ι D' := by
    obtain ⟨L,hL⟩ := hl
    refine ⟨clearing k d • L,fun x => ?_⟩
    change clearing k d * L (logCoord (ι x)) = clearing k d * D.χ x
    rw [hL]
  refine ⟨h.lower hlin ?_ ?_ _,hlin⟩
  · intro x hx
    obtain ⟨z,he⟩ := hz x hx
    refine ⟨(multiplier k d:ℤ)*z,?_⟩
    change clearing k d * D.χ x = _
    rw [he,Int.cast_mul,Int.cast_natCast,multiplier_cast]
  exact ht.comp (continuous_id.div_const (clearing k d))

variable [FiniteDimensional ℝ E]

theorem Embedded.tower (h : Embedded P Q logCoord ι) (hp : RationalLayers P logCoord)
    (hl : LocalLeibman P logCoord) {n : ℕ} (hn : coordDim logCoord ι ≤ n) :
    FilteredTower k n Q := by
  induction n generalizing H with
  | zero =>
    rw [FilteredTower]
    exact dim_zero logCoord ι hp.faithful h.injective (Nat.eq_zero_of_le_zero hn)
  | succ n ih =>
    rw [FilteredTower]
    intro η he
    obtain ⟨B,d,m,L,C,A,hm,hL,hc,hs,ha⟩ := h.menu hp (hl Q ι h) he
    refine ⟨B,d,m,L,C,A,hm,hL,hc,hs,fun i => ?_⟩
    obtain ⟨hlin,hz,ht⟩ := ha i
    obtain ⟨hemb,hlin'⟩ := h.cleared hlin hz ht d m
    exact ih hemb (Nat.le_of_lt_succ ((kernel_dim _ _ hlin').trans_le hn))

theorem ambient_tower (hp : RationalLayers P logCoord) (hl : LocalLeibman P logCoord) :
    FilteredTower k (Module.finrank ℝ E) P :=
  (Embedded.self P logCoord).tower hp hl (Submodule.finrank_le _)

end
end Liouville.Subgrid
