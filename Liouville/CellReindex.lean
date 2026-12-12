import Liouville.CellPacking
namespace Liouville.Interval
open Fit Finset Residues
open scoped Classical
noncomputable section
variable {x d T p M : ℕ} {a : ℝ}

def boxError {k N : ℕ} (t : Fin k → Fin p) (G : (Fin k → Fin N) → ℝ) :=
  ∑ n : Fin k → Fin N,
    ((if ∀ i, (n i).val % p = (t i).val then (p:ℝ)^k else 0) - 1) * G n

def CellFrame.mask (F : CellFrame d T M) (V : Vertex d → Row) (n : CellPoint d T M) :=
  if F.inside n then ∏ A, V A (F.site n A).toNat else 0

variable (s : Finset (Band a x)) (f : Assignment s d) (g w : Row) (z : ℚ)
    (j : Index x T) (u : Directions s f) (r : Fin (modulus s f))

def frame : CellFrame d T (modulus s f) := ⟨first j,r,u⟩

def vertexRows (A : Vertex d) (t : ℕ) := atomValue s g w z t (f (vertexEquiv d A))

theorem frame_mem (b : Box d T) :
    (frame s f j u r).matchesCell b ↔
      residueDir s f 1 b = u ∧ origin 1 (first j) b % modulus s f = r.val := by
  have hp : (modulus s f:ℤ) ≠ 0 := by exact_mod_cast (modulus_pos s f).ne'
  have hd (i : Fin d) : ((residueDir s f 1 b i).val:ℤ) = (b.val.2 i).val % modulus s f := by
    simp only [residueDir,Nat.cast_one,one_mul,Int.toNat_of_nonneg (Int.emod_nonneg _ hp)]
  unfold CellFrame.matchesCell frame
  simp only [← Int.natCast_emod,Int.natCast_inj,← hd]
  exact ⟨fun h => ⟨funext fun i => Fin.ext (h.2 i),h.1⟩,
    fun h => ⟨h.2,fun i => congrArg Fin.val (congrFun h.1 i)⟩⟩

theorem cell_reindex (hp : 0 < p) (hc : Nat.Coprime p (modulus s f)) :
    ∃ t : Fin (d+1) → Fin p,
      cellError s f g w z j p u r =
        boxError t ((frame s f j u r).mask (vertexRows s f g w z)) := by
  let F := frame s f j u r
  obtain ⟨t,ht⟩ := F.grid_vector hp hc
  refine ⟨t,?_⟩
  symm
  unfold boxError
  apply Eq.trans (sum_subset (filter_subset F.inside univ) (by
    intro n hn h
    have he : ¬ F.inside n := fun h' => h (mem_filter.mpr ⟨hn,h'⟩)
    simp only [CellFrame.mask,show ¬ (frame s f j u r).inside n from he,if_false, mul_zero])).symm
  unfold cellError
  apply sum_bij (fun n hn => F.cube n (mem_filter.mp hn).2)
  · intro n hn
    have h := (frame_mem s f j u r _).mp (F.matches_cube n (mem_filter.mp hn).2)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h.1⟩,h.2⟩
  · exact fun _ _ _ _ he => F.cube_inj he
  · intro b hb
    obtain ⟨hb₁,hb₂⟩ := mem_filter.mp hb
    obtain ⟨n,hn,he⟩ := F.cube_surj b ((frame_mem s f j u r b).mpr ⟨(mem_filter.mp hb₁).2,hb₂⟩)
    exact ⟨n,mem_filter.mpr ⟨mem_univ _,hn⟩,he⟩
  intro n hn
  have hh := (mem_filter.mp hn).2
  have he : onGrid j p (F.cube n hh) ↔ ∀ i, (n i).val % p = (t i).val := by
    rw [← ht n,← F.cube_base n hh]
    simp only [origin,one_mul,Int.natCast_dvd_natCast,onGrid]
    rfl
  rw [if_congr he rfl rfl,CellFrame.mask,if_pos hh]
  congr 1
  apply prod_congr rfl
  intro A _
  have h := congrArg Int.toNat (F.cube_site n hh A)
  simp only [Int.toNat_natCast] at h
  unfold vertexRows
  rw [one_mul]
  exact congrArg (fun y => atomValue s g w z y (f (vertexEquiv d A))) h.symm

end
end Liouville.Interval
