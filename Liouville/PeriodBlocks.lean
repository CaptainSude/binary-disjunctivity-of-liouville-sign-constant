import Liouville.OrbitSampling
namespace Liouville.Interval
open Subgrid Finset
noncomputable section
variable {k p m H N : ℕ}

def stretch (r : BlockPoint k m) (n : BlockPoint k H) (i : Fin k) : Fin (m*H) :=
  ⟨(r i).val+(n i).val*m,by
    have h := Nat.mul_le_mul_left m (n i).isLt
    rw [Nat.mul_succ,mul_comm m (n i).val] at h
    omega⟩

theorem stretch_sum (hm : 0 < m) (G : BlockPoint k (m*H) → ℝ) :
    ∑ x, G x = ∑ r : BlockPoint k m, ∑ n : BlockPoint k H, G (stretch r n) := by
  symm
  rw [← Fintype.sum_prod_type (fun y : BlockPoint k m × BlockPoint k H => G (stretch y.1 y.2))]
  apply sum_bij (fun y _ => stretch y.1 y.2)
  · exact fun _ _ => mem_univ _
  · intro b _ c _ h
    have he (i : Fin k) : (b.1 i).val+(b.2 i).val*m = (c.1 i).val+(c.2 i).val*m :=
      congrArg Fin.val (congrFun h i)
    apply Prod.ext
    · funext i
      have hx := congrArg (fun n => n % m) (he i)
      simp only [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (b.1 i).isLt,
        Nat.mod_eq_of_lt (c.1 i).isLt] at hx
      exact Fin.ext hx
    funext i
    have hx := congrArg (fun n => n / m) (he i)
    simp only [Nat.add_mul_div_right _ _ hm,Nat.div_eq_of_lt (b.1 i).isLt,
      Nat.div_eq_of_lt (c.1 i).isLt,zero_add] at hx
    exact Fin.ext hx
  · intro x _
    refine ⟨(fun i => ⟨(x i).val%m,Nat.mod_lt _ hm⟩,fun i => ⟨(x i).val/m,
      (Nat.div_lt_iff_lt_mul hm).mpr (by exact (x i).isLt.trans_eq (mul_comm _ _))⟩),mem_univ _,?_⟩
    funext i
    apply Fin.ext
    simp only [stretch,mul_comm _ m,Nat.mod_add_div]
  exact fun _ _ => rfl

theorem stretch_grid (hm : 0 < m) (hp : 0 < p) (hc : Nat.Coprime p m)
    (t : BlockPoint k p) (G : BlockPoint k (m*H) → ℝ) :
    ∃ v : BlockPoint k m → BlockPoint k p, boxError t G =
      ∑ r, boxError (v r) (fun n : BlockPoint k H => G (stretch r n)) := by
  have h (r : BlockPoint k m) (i : Fin k) : ∃ u : Fin p, ∀ n : BlockPoint k H,
      (stretch r n i).val % p = (t i).val ↔ (n i).val % p = u.val := by
    let c := ((r i).val:ℤ) - (t i).val
    obtain ⟨u,hu⟩ := CellFrame.grid_digit hp hc c (remDigit hm c)
    have he : anchor c (remDigit hm c) = c := by
      rw [anchor,digit_cast,Int.emod_add_mul_ediv]
    refine ⟨u,fun n => ?_⟩
    have hx : (stretch r n i).val % p = (t i).val ↔
        (t i).val ≡ (stretch r n i).val [MOD p] := by
      unfold Nat.ModEq
      rw [Nat.mod_eq_of_lt (t i).isLt,eq_comm]
    rw [hx,Nat.modEq_iff_dvd,← hu,expandCoord,he]
    simp only [c,stretch,Nat.cast_add,Nat.cast_mul]
    convert Iff.rfl using 2; ring
  choose v hv using h
  refine ⟨v,?_⟩
  rw [boxError,stretch_sum hm]
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro n _
  rw [if_congr (forall_congr' (fun i => hv r i n)) rfl rfl]

theorem box_perturb {G F : BlockPoint k H → ℝ} {ε : ℝ} (he : 0 ≤ ε)
    (hp : p ≤ H) (t : BlockPoint k p) (h : ∀ n, |G n - F n| ≤ ε) :
    |boxError t G| ≤ |boxError t F| + ((2:ℝ)^k+1)*ε*(H:ℝ)^k := by
  have h' := box_mass hp t (fun n => G n - F n) he h
  simp only [boxError,mul_sub,sum_sub_distrib] at h'
  have hh := abs_sub_le (boxError t G) (boxError t F) 0
  rw [sub_zero,sub_zero,add_comm] at hh
  exact hh.trans (add_le_add le_rfl h')

end
end Liouville.Interval
