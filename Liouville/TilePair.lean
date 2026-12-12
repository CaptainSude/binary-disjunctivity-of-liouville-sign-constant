import Liouville.TileEmbedding
namespace Liouville.Residues.Cyclic
open Finset
noncomputable section
variable {k M T W N : ℕ} [NeZero N] {δ : ℝ}

structure TileCube (k T M N : ℕ) [NeZero N] (A G : ℕ → ℝ) (δ : ℝ) : Prop where
  prime : N.Prime
  count : k ≤ N
  room : T+k*(2*M) ≤ N
  pos : 0 < T
  nn : 0 ≤ δ
  unitA : ∀ n, A n ∈ Set.Icc (0:ℝ) 1
  unitG : ∀ n, G n ∈ Set.Icc (0:ℝ) 1
  small : cube k (pad T (fun a => G a - A a) : ZMod N → ℝ) ≤ δ^(2^k)

variable {A G : ℕ → ℝ}

theorem TileCube.product (h : TileCube k T M N A G δ) (hk : 0 < k) (W : ℕ)
    (b c : Fin k → ℕ → ℝ) (hb : ∀ i a, |b i a| ≤ 1) (hc : ∀ i a, |c i a| ≤ 1)
    (hd : ∀ i, ∃ s : ℝ, |s| = 1 ∧ ∀ a, b i a - c i a = s*(G a-A a)) :
    |tileSum T M W b - tileSum T M W c| ≤ k*δ*N*N := by
  have hu (u : Fin k → ℕ → ℝ) (hu : ∀ i a, |u i a| ≤ 1) (i : Fin k) (x : ZMod N) :
      |pad T (u i) x| ≤ 1 := by
    unfold pad
    split
    · exact hu _ _
    simp
  have bound (i : Fin k) :
      cube k (fun x : ZMod N => pad T (b i) x - pad T (c i) x) ≤ δ^(2^k) := by
    obtain ⟨s,hs,e⟩ := hd i
    have eq : (fun x : ZMod N => pad T (b i) x - pad T (c i) x) =
        fun x => s*pad T (fun a => G a-A a) x := by
      funext x
      unfold pad
      split
      · exact e _
      simp
    have he : Even (2^k : ℕ) := Even.pow_of_ne_zero (by decide) hk.ne'
    rw [eq,cube_scale,← he.pow_abs,hs,one_pow,one_mul]
    exact h.small
  have hh := all_sites h.prime h.count hk (cut M W) (cut_unit M W)
    _ _ (hu b hb) (hu c hc) h.nn bound
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  rwa [tile_embed hk h.room h.pos W b,tile_embed hk h.room h.pos W c,← sub_div,← sub_div,
    abs_div,abs_div,abs_of_pos hn,div_le_iff₀ hn,div_le_iff₀ hn] at hh

def orientSite (w : Fin k → Bit) (A : ℕ → ℝ) (i : Fin k) (a : ℕ) :=
  matchProb (w i) (A a)

def tilePair (w : Fin k → Bit) (T M W : ℕ) (A : ℕ → ℝ) :=
  tileSum T M W (orientSite w A) + tileSum T M W (fun i a => 1-orientSite w A i a)

theorem TileCube.pair (h : TileCube k T M N A G δ) (hk : 0 < k) (w : Fin k → Bit)
    (W : ℕ) : |tilePair w T M W G - tilePair w T M W A| ≤ 2*k*δ*N*N := by
  have unit (F : ℕ → ℝ) (hf : ∀ n, F n ∈ Set.Icc (0:ℝ) 1) (i : Fin k) (a : ℕ) :
      |orientSite w F i a| ≤ 1 ∧ |1-orientSite w F i a| ≤ 1 := by
    have ht := match_unit (w i) (hf a)
    unfold orientSite
    rw [abs_le,abs_le]
    constructor <;> constructor <;> linarith [ht.1,ht.2]
  have diff (i : Fin k) : ∃ s : ℝ, |s| = 1 ∧ ∀ a,
      orientSite w G i a - orientSite w A i a = s*(G a-A a) := by
    by_cases e : w i = 0
    · exact ⟨1,by simp,fun a => by simp [orientSite,matchProb,e]⟩
    exact ⟨-1,by simp,fun a => by simp [orientSite,matchProb,e]⟩
  have h1 := h.product hk W (orientSite w G) (orientSite w A)
    (fun i a => (unit _ h.unitG i a).1) (fun i a => (unit _ h.unitA i a).1) diff
  have h2 := h.product hk W (fun i a => 1-orientSite w G i a) (fun i a => 1-orientSite w A i a)
    (fun i a => (unit _ h.unitG i a).2) (fun i a => (unit _ h.unitA i a).2) (by
      intro i
      obtain ⟨s,hs,e⟩ := diff i
      exact ⟨-s,by rwa [abs_neg],fun a => by linarith [e a]⟩)
  unfold tilePair
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

end
end Liouville.Residues.Cyclic
