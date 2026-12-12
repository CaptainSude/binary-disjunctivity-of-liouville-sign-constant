import Liouville.CoeffFinite
import Liouville.CoeffInput
namespace Liouville.Coeff
open Finset Tower Filter Topology Residues.Cyclic
noncomputable section
open scoped Classical
variable {I G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
  {M : Model P Γ} {A : M.Sequence I} {E U : ℕ → Finset I} {R : ℕ → ℕ}
  {b B j : ℕ} {δ : ℝ}


theorem LinearInput.cutoff (h : LinearInput) (A : M.Sequence I)
    (pnt : PrimeAsymptotics) (hj : 0 < j) (hd : 0 < δ) :
    ∃ n C N : ℕ, 0 < n ∧ Sparse j n C N ∧ ∀ᶠ i in atTop,
      ∃ K ε : ℝ, 0 ≤ K ∧ 0 ≤ ε ∧
        Mixing (A.D i).vertices (A.Q i) (A.p i) (A.Y i) ((A.Y i)^(6*j+1)) K ε ∧
        2*K+n*C*ε ≤ n*δ/8 := by
  obtain ⟨K,v,hK,hv,hm⟩ := h.mixer A pnt (6*j+1)
  obtain ⟨n,hn⟩ := exists_nat_gt (16*K/δ)
  have hh := (div_lt_iff₀ hd).mp hn
  have hn' : 0 < n := Nat.cast_pos.mp (lt_trans (by positivity) hn)
  obtain ⟨C,N,hsp⟩ := sparse_divisor j n hj
  have hl : Tendsto (fun i => (n:ℝ)*C*(K*(A.p i)^(-v))) atTop (𝓝 0) := by
    simpa using (((tendsto_rpow_neg_atTop hv).comp A.bands.1).const_mul K).const_mul ((n:ℝ)*C)
  refine ⟨n,C,N,hn',hsp,?_⟩
  filter_upwards [hm, A.bands.1.eventually (eventually_gt_atTop 0),
    hl.eventually (gt_mem_nhds (show 0 < n*δ/8-2*K by linarith))] with i hi hp ht
  exact ⟨K,K*(A.p i)^(-v),hK.le,by positivity,hi,by linarith⟩

def Many (A : M.Sequence I) (E : ℕ → Finset I) (δ : ℝ) :=
  0 < δ ∧ ∀ᶠ i in atTop, E i ⊆ (A.D i).edges ∧
    δ*A.Y i*((A.Q i).card:ℝ)^2 ≤ (E i).card

def Huge (Y R : ℕ → ℕ) := ∀ s : ℕ, ∀ᶠ i in atTop, (Y i)^s ≤ R i

def Relation (A : M.Sequence I) (E : ℕ → Finset I) (R : ℕ → ℕ)
    (b B j : ℕ) (a : ℕ → ℝ → ℝ) :=
  ∀ᶠ i in atTop, ∀ e ∈ E i, Near b ((A.Y i:ℝ)^B/(R i:ℝ)^j)
    (((A.D i).q e:ℝ)^j*a i ((A.D i).src e) - ((A.D i).p e:ℝ)^j*a i ((A.D i).dst e))

def ends (A : M.Sequence I) (E : ℕ → Finset I) :=
  fun i => (E i).image (A.D i).src ∪ (E i).image (A.D i).dst

theorem ends_mono (h : ∀ᶠ i in atTop, U i ⊆ E i) (A : M.Sequence I) :
    ∀ᶠ i in atTop, ends A U i ⊆ ends A E i := by
  filter_upwards [h] with i hi
  exact union_subset_union (image_mono _ hi) (image_mono _ hi)
end
end Liouville.Coeff
