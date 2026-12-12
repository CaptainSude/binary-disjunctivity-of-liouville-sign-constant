import Liouville.WaveWindow
namespace Liouville.Abelian
open Finset Sliding Fit Collision
noncomputable section

variable {b q m H X d n : ℕ} {U K L η E τ : ℝ} {G : ℕ → Mesh} {D : FlatFields G b n K}
  {i : ℕ} {F : C(Point b, ℝ)}

structure Frame (D : FlatFields G b n K) (i X H d : ℕ) (F : C(Point b, ℝ))
    (hq : 0 < q) (E η : ℝ) : Prop where
  space : Spaced X H (G i).S
  upper : (G i).Y*H ≤ X
  lower : (X:ℝ) ≤ 200*(G i).Y*H
  speed : ∀ v j, (G i).Y*|(D.w i v) j| ≤ (X:ℝ)^d
  samples : ∀ v x, ∀ hx : x ∈ (G i).S, 0 < (G i).occupied v x →
    ∃ (c : ℝ) (p : Fin q → ℝ) (f : Fin q → ℝ → Fin b → ℝ),
      |clock (G i).Y c x 0| ≤ 1 ∧ (∀ r, |p r| ≤ 1) ∧
      Corrected (D.data i v x hx).a f E ∧
      η*H < |localSum H x (fun j => p (residue hq (x+1+j)) *
        F (wrap (f (residue hq (x+1+j)) (clock (G i).Y c x j))))|

def settings (b m d : ℕ) (hq : 0 < q) (hm : 0 < m) (hu : 0 < U)
    (hl : 0 ≤ L) (he : 0 < η) (ht : 0 < τ) : Sliding.Parameters := by
  letI : NeZero m := ⟨hm.ne'⟩
  letI : NeZero q := ⟨hq.ne'⟩
  exact ⟨q,Fintype.card (Index m q),d+1,U+U*(b*(U*L))*(2*2),η,τ/200,
    hq,Fintype.card_pos,by positivity,he,by positivity⟩

theorem Frame.cluster {P : Fin m → Wave b} {hq : 0 < q}
    (h : Frame D i X H d F hq E η) (hH : 0 < H)
    (hm : 0 < m) (hu : 0 < U) (hl : 0 ≤ L+E) (he : 0 < η) (ht : 0 < τ)
    (hp : Budget P U) (hx : b*U ≤ X)
    (hF : ∀ u, |F (wrap u) - ∑ j, (P j).val u| ≤ η/2)
    (s : Mesh.Selection (G i)) (hs : s.dense τ)
    (ha : ∀ x, ∀ hx : x ∈ s.T, TracksAt (D.data i s.v x (s.inside hx)).a (D.w i s.v) 2 L) :
    Cluster (settings b m d hq hm hu hl he ht) X H := by
  have hy := (G i).positive.le
  refine ⟨tones P q (G i).Y (D.w i s.v),s.T,tones_allowed hp hy (h.speed s.v) hx,
    h.space.sub s.inside,?_,?_⟩
  · change τ/200*X < (s.T.card:ℝ)*H
    have hb := mul_le_mul_of_nonneg_left h.lower ht.le
    have hc := mul_lt_mul_of_pos_right hs.1 (Nat.cast_pos (α := ℝ) |>.mpr hH)
    linarith only [hb,hc]
  intro x hx'
  obtain ⟨c,p,f,hc,hd,hr,hg⟩ := h.samples s.v x (s.inside hx') (ht.trans (hs.2 x hx'))
  exact resonance hq hH hy hl hp hd hF (hr.track (ha x hx'))
    (clock_box hy (mem_Ico.mp (h.space.inside (s.inside hx'))).1 h.upper hc) hg

end
end Liouville.Abelian
