import Liouville.TileConnect
import Liouville.TileRelated
import Liouville.TileFields
namespace Liouville.Tile
open Finset Tower Filter Topology Collision
noncomputable section
open scoped Classical
variable {I G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
  {M : Model P Γ} {A : M.Sequence I} {E : ℕ → Finset I}
  {b D C B n i : ℕ} {δ : ℝ}
variable {J : Fin b → Fin b → ℤ} {K H : ℝ}
variable {d m : ℕ} {R : ℕ → ℕ} {W : ℕ → ℝ}
  {a : Fin b → Coeff.Field ℝ} {z : Coeff.Field ℝ}
  {L : Fin b → Coeff.Field I} {Z : Coeff.Field I}


theorem Scene.construct (s : Scene A E W R d J a z)
    (ha : Aligned A) (pnt : Residues.Cyclic.PrimeAsymptotics) :
    Nonempty (Run A E W d J a z) := by
  obtain ⟨δ,hm⟩ := s.many
  obtain ⟨T,ht,hY⟩ := sequence_blocks ha hm pnt
  obtain ⟨B,hb⟩ := profile_regular s.huge s.width s.degree s.bound s.vertical s.central
  obtain ⟨n,hp,_,hn⟩ := grid_scale hY (B*2)
  obtain ⟨m,L,Z,hq,hl,he⟩ := s.edges
  obtain ⟨H,hh⟩ := links hm s.width hl he
  obtain ⟨k,hk,hj,hg⟩ := uniform J
  let K := max k H
  have hK : 1 ≤ K := hk.trans (le_max_left _ _)
  have hJ : ∀ i j, |(J i j:ℝ)| ≤ K := fun i j => (hj i j).trans (le_max_left _ _)
  obtain ⟨D,C,hD,f,hf⟩ := adjoint s.skew hK hJ hq
  have hdeg : ∀ᶠ i in atTop, ∀ j, ∀ x ∈ Coeff.ends A E i,
      (a j i x).natDegree ≤ d := eventually_all.mpr s.degree
  have hr : ∀ᶠ i in atTop, Nonempty (Frame A E W d J a z K (B*2+3) D C i) := by
    filter_upwards [ht,hb,hn,hh,hdeg,s.vertical,hY.eventually (eventually_ge_atTop 1)]
      with i h₁ h₂ h₃ h₄ h₅ h₆ hy
    have hx (x : ℕ) (hx : x ∈ (T i).S) : (T i).pos x ∈ Coeff.ends A E i := by
      rw [h₁.2.2.2.2.1] at hx
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
      rw [h₁.2.2.2.2.2.1 u hu]
      exact hu
    have hsm : (2:ℝ)/5/n i ≤ 1/(T i).Y := by
      apply h₃.2.trans
      exact one_div_le_one_div_of_le (T i).positive
        (by simpa using pow_le_pow_right₀ hy (show 1 ≤ B*2+1 by omega))
    have hsm' : (2:ℝ)/5/n i ≤ 1/((T i).Y^B)^2 := by
      rw [← pow_mul]
      exact h₃.2.trans (one_div_le_one_div_of_le (pow_pos (T i).positive _)
        (pow_le_pow_right₀ hy (by omega)))
    have hu (x) (hx : x ∈ (T i).S) : Uniform J K (n i) (observe W a z i (T i) x) :=
      (hg (hp i) (one_le_pow₀ hy) (h₂ _ h₁ x hx) hsm').mono (le_max_left _ _)
    have hc := connect (hp i) (h₄ _ h₁) (le_max_right _ _) hu hf
    exact ⟨⟨T i,h₁,n i,hp i,h₃.1,hsm,fun x h j => h₅ j _ (hx x h),
      fun x h => h₆ _ (hx x h),
      fun x h => (h₂ _ h₁ x h).mono (pow_le_pow_right₀ hy (by omega)),
      hu,f,hc,Classical.choice (palette _ _ _)⟩⟩
  obtain ⟨N,hN⟩ := eventually_atTop.mp hr
  exact ⟨⟨fun i => i+N,tendsto_add_atTop_nat N,K,_,D,C,hD,hK,hJ,
    fun i => Classical.choice (hN (i+N) (Nat.le_add_left _ _))⟩⟩

namespace Run
variable (F : Run A E W d J a z)
def flat : FlatFields F.mesh b d F.K :=
  ⟨zero_le_one.trans F.large,fun i => (F.frame i).velocity,fun i => (F.frame i).axis⟩

def fields (hn : ∃ i, J i ≠ 0) : Fields F.mesh b (d+d) F.K :=
  ⟨zero_le_one.trans F.large,fun i => (F.frame i).velocity,
    fun i => (F.frame i).central hn F.bound⟩
end Run
end
end Liouville.Tile
