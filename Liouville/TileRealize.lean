import Liouville.TileTorus
import Liouville.TileAngles
import Liouville.TileRemainder
namespace Liouville.Tile
open Finset Tower Filter Topology Collision
noncomputable section
open scoped Classical
variable {I G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
  {M : Model P Γ} {A : M.Sequence I} {E : ℕ → Finset I}
  {b D B n i q r : ℕ} {C : Coeff.Chart M} {δ : ℝ}
open Sliding Fit
variable {F : C(Abelian.Torus M.h, ℝ)} {η : ℝ}
  {U : Scales} {φ : ℕ → ℕ}


theorem TorusData.realize (ht : TorusData A U φ) (hφ : Tendsto φ atTop atTop)
    (D : Coeff.Normalized A C)
    (s : Run A D.U D.D.width M.N 0 (D.X.x-D.r) 0) :
    Abelian.Realization s.angular U φ := by
  obtain ⟨σ,F,η,q,hq,hσ,hη,hF⟩ := ht
  let Q := D.b*q
  have hQ : 0 < Q := Nat.mul_pos D.horizontal.den hq
  have hr := periodic_correction D Q hQ (dvd_mul_right _ _)
  have ht' := hσ.comp s.grows
  have hl := U.long.comp (hφ.comp ht')
  refine ⟨σ ∘ s.ψ,F,Q,s.B+3,hQ,0,η,ht',le_rfl,hη,?_⟩
  filter_upwards [s.grows.eventually hF,s.grows.eventually hr,s.angular_speed,
    s.height.eventually (eventually_ge_atTop 1),
    s.grows.eventually D.many.2,s.grows.eventually (Coeff.Rescaled.length_one A),
    hl.eventually (eventually_gt_atTop 0)] with i hF hr hs hy he hL hh
  let X := U.X (φ (σ (s.ψ i)))
  let H := U.H (φ (σ (s.ψ i)))
  let T := (s.frame i).T
  have hf := (s.frame i).fits
  obtain ⟨hsp,hu,hd,hf'⟩ := hF
  have hspace : Spaced X H T.S := by
    apply hsp.sub
    rw [show T.S = _ from hf.2.2.2.2.1]
    exact image_mono _ (ends_subset he.1)
  have hup : T.Y*H ≤ X :=
    (mul_le_mul_of_nonneg_right hf.2.2.1 (Nat.cast_nonneg _)).trans hu
  have hlow : (X:ℝ) ≤ 200*T.Y*H := by
    apply hd.trans
    exact mul_le_mul_of_nonneg_right (by linarith only [hf.2.2.2.1]) (by positivity)
  have hY : T.Y ≤ X := (le_mul_of_one_le_right T.positive.le
    (by exact_mod_cast (show 1 ≤ H from hh))).trans hup
  refine ⟨hspace,hup,hlow,hs X hY,?_⟩
  intro x hx
  obtain ⟨hmem,hlabel⟩ := hf.vertex hx
  obtain ⟨hx',ht⟩ := hf' _ (ends_subset he.1 hmem)
  rw [hlabel] at hx' ht
  obtain ⟨p,hp,hu⟩ := ht.multiple hQ (dvd_mul_left _ _)
  obtain ⟨P,hP⟩ := hr _ hmem
  obtain ⟨c,hc,he⟩ := physical_clock (mem_Ico.mp (hspace.inside hx)).1 hy
    (show 0 < H from hh) hup (zero_lt_one.trans_le hL) hx'
    (show D.D.width (s.ψ i) = _ from rfl)
  refine ⟨p,fun j => radians M ((A.D (s.ψ i)).path (T.pos x)) (x+1+j),hp,hu,?_⟩
  intro v _
  refine ⟨c,0,P,hc,by intro t u _ _ j; simp,?_⟩
  intro j _ k
  obtain ⟨l,hl⟩ := hP (x+1+j) k
  refine ⟨l,?_⟩
  rw [s.angular_eval]
  dsimp only [radians,Pi.add_apply,Pi.zero_apply,observe,point]
  rw [hl,show (s.frame i).T.Y = (s.mesh i).Y from rfl,he]
  ring
end
end Liouville.Tile
