import Liouville.PhysicalGrid
namespace Liouville.Interval
open Fit Finset Residues
noncomputable section
open scoped Classical
variable {x T d p : ℕ} {a : ℝ} (s : Finset (Band a x)) (f : Assignment s d)

def gridError (g w : Row) (z : ℚ) (j : Index x T) (p : ℕ) (u : Directions s f) :=
  ∑ c : Box d T with residueDir s f 1 c = u,
    ((if onGrid j p c then (p:ℝ)^(d+1) else 0) - 1) * values s f g w z 1 (first j) c

theorem embed_dir (j : Index x T) (hp : 0 < p) (b : Box d (size j p)) :
    residueDir s f 1 (embedCube j hp b) = residueDir s f p b := by
  funext i
  apply Fin.ext
  simp only [residueDir,Nat.cast_one,one_mul]
  rfl

theorem embed_values (g w : Row) (z : ℚ) (j : Index x T) (hp : 0 < p)
    (b : Box d (size j p)) :
    values s f g w z 1 (first j) (embedCube j hp b) = values s f g w z p (offset j p) b := by
  simp only [values,one_mul,embed_site]

theorem grid_sum (g w : Row) (z : ℚ) (j : Index x T) (hp : 0 < p) (u : Directions s f) :
    rawSum s f g w z (size j p) p (offset j p) u =
    ∑ c ∈ (univ.filter (fun c : Box d T => residueDir s f 1 c = u)).filter (onGrid j p),
      values s f g w z 1 (first j) c := by
  unfold rawSum
  apply sum_bij (fun b _ => embedCube j hp b)
  · intro b hb
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(embed_dir s f j hp b).trans
      (mem_filter.mp hb).2⟩,embed_onGrid j hp b⟩
  · exact fun _ _ _ _ he => embed_injective j hp he
  · intro c hc
    obtain ⟨hc₁,hc₂⟩ := mem_filter.mp hc
    obtain ⟨b,rfl⟩ := embed_surjective j hp c hc₂
    exact ⟨b,mem_filter.mpr ⟨mem_univ _,(embed_dir s f j hp b).symm.trans
      (mem_filter.mp hc₁).2⟩,rfl⟩
  exact fun b _ => (embed_values s f g w z j hp b).symm

theorem raw_grid (g w : Row) (z : ℚ) (j : Index x T) (hp : 0 < p) (u : Directions s f) :
    rawError s f g w z j p u = gridError s f g w z j p u := by
  rw [rawError,grid_sum s f g w z j hp u,gridError]
  simp only [sub_mul,one_mul,sum_sub_distrib,ite_mul,zero_mul,← sum_filter,← mul_sum]
  rfl

def cellError (g w : Row) (z : ℚ) (j : Index x T) (p : ℕ) (u : Directions s f)
    (r : Fin (modulus s f)) :=
  ∑ c ∈ (univ.filter (fun c : Box d T => residueDir s f 1 c = u)).filter
      (fun c => origin 1 (first j) c % modulus s f = r.val),
    ((if onGrid j p c then (p:ℝ)^(d+1) else 0) - 1) * values s f g w z 1 (first j) c

theorem select_origin (g w : Row) (z : ℚ) (j : Index x T) (u : Directions s f) :
    ∃ r : Fin (modulus s f), ∀ p : ℕ, 0 < p →
      rawError s f g w z j p u = cellError s f g w z j p u r := by
  have hr : ∃ r : Fin (modulus s f), ∀ c : Box d T, residueDir s f 1 c = u →
      values s f g w z 1 (first j) c ≠ 0 → origin 1 (first j) c % modulus s f = r.val := by
    by_cases h : ∃ c : Box d T, residueDir s f 1 c = u ∧ values s f g w z 1 (first j) c ≠ 0
    · obtain ⟨b,hb,hv⟩ := h
      exact ⟨⟨_,Nat.mod_lt (origin 1 (first j) b) (modulus_pos s f)⟩,fun c hc ht =>
        common_origin s f g w z 1 (first j) 1 (first j) c b ht hv (hc.trans hb.symm)⟩
    exact ⟨⟨0,modulus_pos s f⟩,fun c hc ht => False.elim (h ⟨c,hc,ht⟩)⟩
  obtain ⟨r,hr⟩ := hr
  refine ⟨r,fun p hp => ?_⟩
  rw [raw_grid s f g w z j hp u]
  symm
  unfold gridError cellError
  apply sum_subset (filter_subset _ _)
  intro c hc hn
  rw [show values s f g w z 1 (first j) c = 0 from
    by_contra fun h => hn (mem_filter.mpr ⟨hc,hr c (mem_filter.mp hc).2 h⟩),mul_zero]

end
end Liouville.Interval
