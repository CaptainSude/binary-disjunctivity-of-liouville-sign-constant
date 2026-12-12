import Liouville.WaveTorus
namespace Liouville.Abelian
open Finset Polynomial Sliding Fit Collision Filter
noncomputable section

variable {b q H X d n : ℕ} {K η E : ℝ} {G : ℕ → Mesh} {D : FlatFields G b n K}
  {i : ℕ} {F : C(Torus b, ℝ)} {hq : 0 < q}

structure Coordinates (D : FlatFields G b n K) (i X H d : ℕ) (F : C(Torus b, ℝ))
    (hq : 0 < q) (E η : ℝ) : Prop where
  space : Spaced X H (G i).S
  upper : (G i).Y*H ≤ X
  lower : (X:ℝ) ≤ 200*(G i).Y*H
  speed : ∀ v j, (G i).Y*|(D.w i v) j| ≤ (X:ℝ)^d
  original : ∀ x, ∀ hx : x ∈ (G i).S,
    ∃ (p : Fin q → ℝ) (u : ℕ → Fin b → ℝ), (∀ r, |p r| ≤ 1) ∧
      η*H < |localSum H x (fun j => p (residue hq (x+1+j)) * F (angles (u j)))| ∧
      ∀ v, 0 < (G i).occupied v x →
        ∃ (c : ℝ) (g : ℝ → Fin b → ℝ) (P : Fin b → ℤ[X]),
          |clock (G i).Y c x 0| ≤ 1 ∧ Smooth g E ∧
          ∀ j < H, ∀ k, ∃ l : ℤ,
            let t := clock (G i).Y c x j
            u j k = ((D.data i v x hx).a t + g t) k +
              (((P k).eval (↑(x+1+j):ℤ) : ℤ):ℝ)*(2*Real.pi)/(q:ℝ) + l*(2*Real.pi)

theorem Coordinates.frame {W : C(Point b, ℝ)} (hw : ∀ a, W (wrap a) = F (angles a))
    (h : Coordinates D i X H d F hq E η) :
    Frame D i X H d W hq E η := by
  refine ⟨h.space,h.upper,h.lower,h.speed,?_⟩
  intro v x hx ho
  obtain ⟨p,u,hp,hu,hr⟩ := h.original x hx
  obtain ⟨c,g,P,hc,hg,he⟩ := hr v ho
  let a := (D.data i v x hx).a
  let f := fun r : Fin q => fun t => a t + g t + shift P r
  refine ⟨c,p,f,hc,hp,hg.corrected P a,?_⟩
  have ha (j) (hj : j < H) : wrap (u j) =
      wrap (f (residue hq (x+1+j)) (clock (G i).Y c x j)) :=
    rational_wrap P hq (x+1+j) (he j hj)
  apply lt_of_lt_of_eq hu
  apply congrArg abs
  apply sum_congr rfl
  intro j hj
  dsimp only
  rw [← hw,ha j (mem_range.mp hj)]

def Realization (D : FlatFields G b n K) (A : Scales) (φ : ℕ → ℕ) :=
  ∃ (ψ : ℕ → ℕ) (F : C(Torus b, ℝ)) (q d : ℕ) (hq : 0 < q) (E η : ℝ),
    Tendsto ψ atTop atTop ∧ 0 ≤ E ∧ 0 < η ∧
    ∀ᶠ i in atTop, Coordinates D i (A.X (φ (ψ i))) (A.H (φ (ψ i))) d F hq E η

theorem Realization.present {A : Scales} {φ : ℕ → ℕ} (h : Realization D A φ) :
    Presentation D A φ := by
  obtain ⟨ψ,F,q,d,hq,E,η,hψ,hE,he,hf⟩ := h
  obtain ⟨W,hw⟩ := torus_extension F
  exact ⟨ψ,W,q,d,hq,E,η,hψ,hE,he,hf.mono (fun _ hi => hi.frame hw)⟩

end
end Liouville.Abelian
