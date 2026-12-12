import Liouville.ProgressionNet
import Liouville.SeedLimits
namespace Liouville
open Filter Topology Residues
noncomputable section

/-- An abstract class of bounded sequences of fixed complexity.
Stability permits arbitrary positive integer changes of step. -/
structure OrbitClass where
  family : Set (ℕ → ℝ)
  bounded : ∀ f ∈ family, ∀ t, |f t| ≤ 1
  progression : ∀ f ∈ family, ∀ u d : ℕ, 0 < d → (fun i => f (u+d*i)) ∈ family
  nets : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ B : ℕ in atTop,
    ∃ N : ℕ, 0 < N ∧ Real.log N ≤ C * Real.log B ∧
    ∃ net : Fin N → Fin B → ℝ, (∀ r i, |net r i| ≤ 1) ∧
      ∀ f ∈ family, ∃ r, ∀ i : Fin B, |net r i - f i.val| ≤ ε

namespace OrbitClass
variable (O : OrbitClass)

def onTiles (T : ℕ) (g : ℕ → ℝ) :=
  ∀ q, ∃ f ∈ O.family, ∀ i < T, g (q*T+i) = f i

theorem net {ε : ℝ} (he : 0 < ε) : ∀ᶠ B : ℕ in atTop,
    ∀ D T, D*B ≤ T → ∀ g, O.onTiles T g → ProgressionNet B D g ε := by
  obtain ⟨C,hC,h⟩ := O.nets ε he
  have hl := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (Real.isLittleO_log_id_atTop.def (by positivity : 0 < (ε/8)/C))
  filter_upwards [h,hl] with B hB hb
  obtain ⟨N,hN,hsize,net,hbound,hnet⟩ := hB
  intro D T ht g hg
  refine ⟨T,ht,N,hN,net,hbound,?_,?_⟩
  · intro d _ hd q u _
    obtain ⟨f,hf,heq⟩ := hg q
    obtain ⟨r,hr⟩ := hnet _ (O.progression f hf u d hd)
    refine ⟨r,fun i hi => ?_⟩
    rw [heq _ hi]
    exact hr i
  · simp only [id_eq,Real.norm_eq_abs,Nat.abs_cast] at hb
    apply hsize.trans
    apply (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hb) hC.le).trans_eq
    field_simp

end OrbitClass

def LocalRows (a : ℝ) (X : ℕ → ℕ) (g : ℕ → ℕ → ℝ) :=
  ∃ O : OrbitClass, ∀ᶠ n in atTop, ∃ T : ℕ, strideCap a (X n) * blockLen a (X n) ≤ T ∧
    O.onTiles T (g n)

theorem LocalRows.blocks {a : ℝ} {X : ℕ → ℕ} {g : ℕ → ℕ → ℝ}
    (h : LocalRows a X g) (ha : 0 < a) (hx : Tendsto X atTop atTop) :
    ProgressionBlocks a X g := by
  obtain ⟨O,h⟩ := h
  have hb : Tendsto (fun n => blockLen a (X n)) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((radius_grows ha).comp hx)
  intro ε he
  filter_upwards [hb.eventually (O.net he),h] with n hn hT
  obtain ⟨T,ht,hg⟩ := hT
  exact hn _ T ht _ hg

end
end Liouville
