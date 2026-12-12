import Liouville.StrongClosurePackMono
namespace Liouville.Tower.Closure
open Finset
noncomputable section
variable {G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
variable {N d M a b p q r s : ℕ} {ρ B t L : ℝ} {coord : G → Fin d → ℝ}
variable {X Y Z E F R S : ℝ → G}

open Replicate ClusterPack
open scoped Classical
variable {I : Type} {D : Network ℝ I G} {U : State D P Γ}
  {Pr : Finset ℕ} {k K H Y₀ : ℕ} {R' C B₀ : ℝ}
  {A T : Point → Point → Prop} {x y z : Point}
variable {B₁ : ℝ}


theorem Atlas.of_network (sys : System P Γ)
    (hp : ∀ x ∈ D.vertices, D.path x ∈ P) (poly : ∀ E ∈ P, Poly coord N E) :
    Atlas U coord N :=
  ⟨sys, fun x hx => P.mul_mem (hp x (U.A.vsub hx)) (U.adjusted x).1, poly⟩

theorem oriented_windows (a : Atlas U coord N)
    (hb : B₀ ≤ B₁) (hinv : ∀ g, box coord B₀ g → box coord B₁ g⁻¹)
    (net : ∀ i ∈ U.A.links,
      OnWindows coord N B₀ R' L (D.src i*L/D.q i) (D.dst i*L/D.p i) (D.left i)) :
    ∀ i ∈ (both U.A).links, OnWindows coord N B₁ R' L
      ((oriented D).src i*L/(oriented D).q i) ((oriented D).dst i*L/(oriented D).p i)
      ((oriented D).left i) := by
  rintro ⟨i,b⟩ hi
  have hi' : i ∈ U.A.links := mem_both.mp hi
  have he := net i hi'
  cases b
  · exact he.mono hb
  have hm := a.error (U.A.endpoints _ hi').1 (U.A.endpoints _ hi').2 (U.good i hi')
  exact ⟨a.poly _ (P.inv_mem hm), fun t ht => hinv _ (he.symm.2 t ht)⟩

/-- A bound on the original source window controls the error near
both endpoints, with an interpolation factor independent of the prime band. -/
theorem source_windows (geo : Window U.A.verts Pr R' Y₀)
    (a : Atlas U coord N) (hl : 0 < L) (hb : 0 ≤ B₀)
    (mem : ∀ i ∈ U.A.links, D.p i ∈ Pr ∧ D.q i ∈ Pr)
    (hn : Narrow U (R'/10))
    (net : ∀ i ∈ U.A.links, ∀ t : ℝ, |D.q i*t/L - D.src i| ≤ 1 →
      box coord B₀ (D.left i t)) :
    ∀ i ∈ U.A.links, OnWindows coord N (enlarged B₀ 6 N) R' L
      (D.src i*L/D.q i) (D.dst i*L/D.p i) (D.left i) := by
  intro i hi
  obtain ⟨hx,hy⟩ := U.A.endpoints i hi
  obtain ⟨hp,hq⟩ := mem i hi
  obtain ⟨hq₁,hq₂⟩ := geo.band _ hq
  have hpoly := a.poly _ (a.error hx hy (U.good i hi))
  have hr := geo.positive
  have hd : near ((1:ℕ)*R') (D.src i,D.p i) (D.dst i,D.q i) := by
    apply (hn i hi).trans
    push_cast
    linarith
  have hbase : ∀ t, |t-D.src i*L/D.q i| ≤ L/(2*R') → box coord B₀ (D.left i t) := by
    intro t ht
    apply net i hi
    change (D.q i:ℝ)*t ∈ Priming.window (D.src i) L
    rw [Priming.mem_window hl,mul_comm L]
    exact narrow_slope hr hq₁ hq₂ hl ht
  refine ⟨hpoly,?_⟩
  intro t ht
  obtain ⟨ht',_⟩ := both_slopes geo hl (x:=(D.src i,D.p i)) (y:=(D.dst i,D.q i))
    (mem_product.mpr ⟨hx,hp⟩) (mem_product.mpr ⟨hy,hq⟩) hd ht
  apply enlarge_box hpoly hb (by positivity : 0 < L/(2*R')) (by norm_num : (0:ℝ) ≤ 6)
    hbase t
  have hf := wide_arg hr hq₁ hl (by positivity) ht'
  norm_num at hf
  exact hf

theorem original_windows (geo : Window U.A.verts Pr R' Y₀)
    (a : Atlas U coord N) (hl : 0 < L) (hb : 0 ≤ B₀)
    (mem : ∀ i ∈ U.A.links, D.p i ∈ Pr ∧ D.q i ∈ Pr)
    (hn : Narrow U (R'/10))
    (net : ∀ i ∈ D.edges, ∀ t : ℝ, |D.q i*t/L - D.src i| ≤ 1 →
      box coord B₀ (D.left i t))
    (hw : enlarged B₀ 6 N ≤ B₁)
    (hinv : ∀ g, box coord (enlarged B₀ 6 N) g → box coord B₁ g⁻¹) :
    ∀ i ∈ (both U.A).links, OnWindows coord N B₁ R' L
      ((oriented D).src i*L/(oriented D).q i) ((oriented D).dst i*L/(oriented D).p i)
      ((oriented D).left i) :=
  oriented_windows a hw hinv (source_windows geo a hl hb mem hn (fun i hi => net i (U.A.esub hi)))
end
end Liouville.Tower.Closure
