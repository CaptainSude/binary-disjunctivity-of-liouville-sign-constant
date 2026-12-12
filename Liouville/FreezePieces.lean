import Liouville.PeriodBlocks
namespace Liouville.Interval
open Finset
noncomputable section
abbrev BoxTest (k : ℕ) := (Fin k → ℕ) → ℝ

def onBox (H : ℕ) {k : ℕ} (F : BoxTest k) (n : BlockPoint k H) :=
  F (fun i => (n i).val)

def UniformGrid {k : ℕ} (U : Set (BoxTest k)) :=
  ∀ δ : ℝ, 0 < δ → ∃ B R : ℕ, ∀ Y N : ℕ, 2 ≤ Y → R*Y^2 ≤ N →
    ∀ F ∈ U, ∃ bad : Finset ℕ, bad.card ≤ B ∧
    ∀ p : ℕ, p.Prime → p ≤ Y → p ∉ bad → ∀ t : BlockPoint k p,
      |boxError t (onBox N F)| ≤ δ*(N:ℝ)^k

def Freezes {k : ℕ} (U : Set (BoxTest k)) (m L N : ℕ) (ε : ℝ) (F : BoxTest k) :=
  ∀ H : ℕ, 0 < H → L*(m*H) ≤ N → ∀ a : Fin k → ℕ, (∀ i, a i + m*(H-1) < N) →
    ∃ G ∈ U, ∀ n : BlockPoint k H,
      |F (fun i => a i + m*(n i).val) - onBox H G n| ≤ ε

def patch {k K H : ℕ} (N : ℕ) (F : BoxTest k) (b : BlockPoint k K) (n : BlockPoint k H) :=
  if ∀ i, joinPoint b n i < N then F (joinPoint b n) else 0

theorem patch_sum {k H K N p : ℕ} (hh : 0 < H) (hn : N ≤ K*H) (hp : 0 < p)
    (t : BlockPoint k p) (F : BoxTest k) :
    ∃ u : BlockPoint k K → BlockPoint k p,
      boxError t (onBox N F) = ∑ b, boxError (u b) (patch (H := H) N F b) := by
  choose u hu using fun b : BlockPoint k K => translate_grid hp t b H
  let G := fun x : Fin k → ℕ =>
    ((if ∀ i, x i % p = (t i).val then (p:ℝ)^k else 0)-1) * F x
  refine ⟨u,(joined_sum hh hn G).trans ?_⟩
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro n _
  unfold patch G
  rw [if_congr (hu b n) rfl rfl,mul_ite,mul_zero]

variable {d H K N m L B Y : ℕ} {δ ε : ℝ} {U : Set (BoxTest (d+1))} {F : BoxTest (d+1)}

theorem freeze_patch (hf : Freezes U m L N ε F) (hm : 0 < m) (hh : 0 < H)
    (hn : (K-1)*(m*H) ≤ N) (hl : L*(m*H) ≤ N) (hy : Y ≤ H)
    (he : 0 ≤ ε) (hd : ((2:ℝ)^(d+1)+1)*ε ≤ δ)
    (hU : ∀ G ∈ U, ∃ bad : Finset ℕ, bad.card ≤ B ∧
      ∀ p : ℕ, p.Prime → p ≤ Y → p ∉ bad → ∀ t : BlockPoint (d+1) p,
        |boxError t (onBox H G)| ≤ δ*(H:ℝ)^(d+1))
    (b : BlockPoint (d+1) K) (hb : b ∉ outerBlocks d K) :
    ∃ bad : Finset ℕ, bad.card ≤ m^(d+1)*B ∧
      ∀ p : ℕ, p.Prime → p ≤ Y → p ∉ bad → Nat.Coprime p m → ∀ t : BlockPoint (d+1) p,
        |boxError t (patch (H := m*H) N F b)| ≤ 2*δ*((m*H:ℕ):ℝ)^(d+1) := by
  let a := fun (r : BlockPoint (d+1) m) i => (r i).val + (b i).val*(m*H)
  have hjoin (r : BlockPoint (d+1) m) (n : BlockPoint (d+1) H) :
      joinPoint b (stretch r n) = fun i => a r i + m*(n i).val := by
    funext i
    unfold joinPoint stretch a
    simp only
    ring
  have ha (r : BlockPoint (d+1) m) (i : Fin (d+1)) : a r i + m*(H-1) < N := by
    let n : BlockPoint (d+1) H := fun _ => ⟨H-1,by omega⟩
    have h := outer_clear hb hn (stretch r n) i
    rw [hjoin] at h
    exact h
  choose G hg herr using fun r => hf H hh hl (a r) (ha r)
  choose bad hc hbound using fun r => hU (G r) (hg r)
  refine ⟨univ.biUnion bad,?_,fun p hp hpy hbad hcop t => ?_⟩
  · apply card_biUnion_le.trans
    exact (sum_le_sum (fun r _ => hc r)).trans_eq (by simp [BlockPoint])
  obtain ⟨v,hv⟩ := stretch_grid hm hp.pos hcop t (patch (H := m*H) N F b)
  rw [hv]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (g := fun _ => 2*δ*(H:ℝ)^(d+1)) ?_).trans_eq
  · simp [BlockPoint,mul_pow]
    ring
  intro r _
  have hx := hbound r p hp hpy (fun h => hbad (mem_biUnion.mpr ⟨r,mem_univ _,h⟩)) (v r)
  have happrox (n : BlockPoint (d+1) H) :
      |patch N F b (stretch r n) - onBox H (G r) n| ≤ ε := by
    rw [patch,if_pos (outer_clear hb hn _),hjoin]
    exact herr r n
  apply (box_perturb he (hpy.trans hy) (v r) happrox).trans
  linarith only [hx,mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ (H:ℝ)^(d+1))]

end
end Liouville.Interval
