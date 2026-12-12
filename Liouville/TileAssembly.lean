import Liouville.Refine
namespace Liouville.Residues.Cyclic
open Finset Filter
noncomputable section

def assemble (x T : ℕ) (s : ℕ → Tests) (A : ℕ → ℝ) (n : ℕ) :=
  let j := (n-(x+1))/T
  project T (s j) (onTile A x T j) ((n-(x+1))%T)

variable {k W x T M : ℕ} {A : ℕ → ℝ} {γ c : ℝ}

theorem assembled_unit (x T : ℕ) (s : ℕ → Tests) (ha : ∀ i, A i ∈ Set.Icc (0:ℝ) 1)
    (n : ℕ) : assemble x T s A n ∈ Set.Icc (0:ℝ) 1 :=
  project_unit (A := onTile A x T ((n-(x+1))/T)) (fun _ => ha _) T _ _

theorem assembled_read (x : ℕ) (s : ℕ → Tests) (A : ℕ → ℝ) (j : ℕ) {i : ℕ} (hi : i < T) :
    onTile (assemble x T s A) x T j i = project T (s j) (onTile A x T j) i := by
  have ht : 0 < T := by omega
  simp only [onTile,assemble,Nat.add_assoc (x+1),Nat.add_sub_cancel_left,Nat.mul_add_div ht,
    Nat.div_eq_of_lt hi,Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt hi]

theorem assembled_balanced (x T : ℕ) (s : ℕ → Tests) (A : ℕ → ℝ) :
    balanced x T A (assemble x T s A) := by
  intro j φ
  have h := project_orthogonal T (onTile A x T j) (s := s j)
    (F := fun i => φ (project T (s j) (onTile A x T j) i))
    (fun i l he => congrArg φ (project_respects T (s j) _ i l he))
  refine Eq.trans (sum_congr rfl ?_) h
  intro i hi
  rw [assembled_read x s A j (mem_range.mp hi)]

structure InverseAt (D : TileScale k W γ) (M : ℕ) (c : ℝ)
    (allowed : (ℕ → Bool) → Prop) where
  N : ℕ
  nz : NeZero N
  prime : N.Prime
  count : k ≤ N
  room : D.B*M+k*(2*M) ≤ N
  upper : N ≤ D.C*(D.B*M)
  inverse : @Inverse k (D.B*M) N nz D.δ c allowed

structure Family {k W : ℕ} {γ : ℝ} (D : TileScale k W γ) where
  allowed : ℕ → (ℕ → Bool) → Prop
  c : ℝ
  pos : 0 < c
  available : ∀ᶠ M in atTop, Nonempty (InverseAt D M c (allowed (D.B*M)))

namespace Family
variable {D : TileScale k W γ} (R : Family D)

def depth := (exists_nat_gt (1 / R.c^2)).choose

theorem depth_bound : 1 < R.depth*R.c^2 := by
  have := R.pos
  exact (div_lt_iff₀ (by positivity : 0 < R.c^2)).mp (exists_nat_gt (1/R.c^2)).choose_spec

def good {M : ℕ} (Q : InverseAt D M R.c (R.allowed (D.B*M))) (F : ℕ → ℝ) (s : Tests) :=
  letI := Q.nz
  s.length ≤ R.depth ∧ (∀ b ∈ s, R.allowed (D.B*M) b) ∧
    cube k (pad (D.B*M) (fun i => project (D.B*M) s F i - F i) : ZMod Q.N → ℝ) ≤ D.δ^(2^k)

open Classical in
def tests (M : ℕ) (F : ℕ → ℝ) : Tests :=
  if h : Nonempty (InverseAt D M R.c (R.allowed (D.B*M))) then
    if e : ∃ s, R.good h.some F s then e.choose else []
  else []

theorem tests_good (h : Nonempty (InverseAt D M R.c (R.allowed (D.B*M)))) (hm : 0 < M)
    (ha : ∀ i, A i ∈ Set.Icc (0:ℝ) 1) : R.good h.some A (R.tests M A) := by
  classical
  letI := h.some.nz
  have e : ∃ s, R.good h.some A s :=
    regular_partition (Nat.mul_pos D.pos hm) R.pos h.some.inverse ha R.depth_bound
  rw [tests,dif_pos h,dif_pos e]
  exact e.choose_spec

def cuts (x M : ℕ) (A : ℕ → ℝ) (j : ℕ) := R.tests M (onTile A x (D.B*M) j)
def projected (x M : ℕ) (A : ℕ → ℝ) := assemble x (D.B*M) (R.cuts x M A) A

theorem local_cube (h : Nonempty (InverseAt D M R.c (R.allowed (D.B*M)))) (hm : 0 < M)
    (ha : ∀ i, A i ∈ Set.Icc (0:ℝ) 1) (x j : ℕ) :
    @TileCube k (D.B*M) M h.some.N h.some.nz (onTile A x (D.B*M) j)
      (onTile (R.projected x M A) x (D.B*M) j) D.δ := by
  letI := h.some.nz
  refine ⟨h.some.prime,h.some.count,h.some.room,Nat.mul_pos D.pos hm,D.hd.le,
    fun _ => ha _,fun _ => assembled_unit _ _ _ ha _,?_⟩
  have ht := R.tests_good h hm (A := onTile A x (D.B*M) j) (fun _ => ha _)
  refine le_trans (le_of_eq ?_) ht.2.2
  apply congrArg (cube k)
  funext z
  unfold pad
  split
  next hi => dsimp only; rw [projected,assembled_read _ _ _ _ hi]; rfl
  rfl

variable {w : Fin k → Bit} {X P : ℕ → ℕ} {η budget ε : ℝ}

def freeze (w : Fin k → Bit) (P : ℕ → ℕ) (L : RemoteSource k X W η budget) :
    Frozen w X P W η budget where
  toRemoteSource := L
  G n := R.projected (X n) (P (X n)) (L.predictor.A (L.sub n))
  unit _ := assembled_unit _ _ _ (L.predictor.unit _)

theorem projections (hx : Tendsto X atTop atTop) (hg : GoodPath w ε P)
    (L : RemoteSource k X W η budget) :
    ∀ᶠ n in atTop, Nonempty ((R.freeze w P L).Projection D n) := by
  have ht := hg.grows.comp hx
  filter_upwards [ht.eventually R.available,ht.eventually (eventually_ge_atTop 1)] with n h hm
  exact ⟨⟨h.some.N,h.some.nz,h.some.upper,
    R.local_cube h hm (L.predictor.unit (L.sub n)) (X n),assembled_balanced _ _ _ _⟩⟩

end Family
end
end Liouville.Residues.Cyclic
