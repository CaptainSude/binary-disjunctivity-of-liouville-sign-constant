import Liouville.StrongClosureWide
import Liouville.ReplicateLaws
import Liouville.ClusterPackLocation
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

def near (C : ℝ) (x y : Point) := |x.2*x.1-y.2*y.1| ≤ C

theorem spread (geo : Window U.A.verts Pr R' Y₀) {F : Finset Point}
    (bound : C ≤ H*R') (hs : F ⊆ U.A.verts ×ˢ Pr)
    (hf : ∀ y ∈ F, near C x y) :
    F.card ≤ (F.image Prod.snd).card * (2*H+1) := by
  have sub : F.image Prod.snd ⊆ Pr := by
    intro q hq
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
    exact (mem_product.mp (hs hy)).2
  have geo' : Window U.A.verts (F.image Prod.snd) R' Y₀ :=
    ⟨geo.positive, fun _ h => geo.band _ (sub h),geo.range,geo.separated⟩
  apply geo'.spread (s:=location R' x)
  · intro y hy
    exact mem_product.mpr ⟨(mem_product.mp (hs hy)).1, mem_image_of_mem _ hy⟩
  intro y hy
  rw [abs_sub_comm,location,location,← sub_div,abs_div,abs_of_pos geo.positive,
    div_le_iff₀ geo.positive]
  exact (hf y hy).trans bound

theorem separated (geo : Window U.A.verts Pr R' Y₀) (bound : C ≤ H*R') (hq : q ∈ Pr) :
    (U.A.verts.filter fun z => near C x (z,q)).card ≤ 2*H+1 := by
  let f : ℝ ↪ Point := ⟨fun y => (y,q),fun _ _ he => (Prod.mk.inj he).1⟩
  let F := U.A.verts.filter fun z => near C x (z,q)
  have hs : F.map f ⊆ U.A.verts ×ˢ Pr := by
    intro w hw
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hw
    exact mem_product.mpr ⟨(mem_filter.mp hy).1,hq⟩
  have hf : ∀ w ∈ F.map f, near C x w := by
    intro w hw
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hw
    exact (mem_filter.mp hy).2
  have hl : (F.map f).image Prod.snd ⊆ {q} := by
    intro w hw
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hw
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hz
    exact mem_singleton_self q
  have ht := (spread geo bound hs hf).trans
    (Nat.mul_le_mul_right _ (card_le_card hl))
  rwa [card_map,card_singleton,one_mul] at ht

def rel (U : State D P Γ) (Pr : Finset ℕ) (coord : G → Fin d → ℝ) (N : ℕ)
    (B R' L C : ℝ) (x y : Point) :=
  x ∈ U.A.verts ×ˢ Pr ∧ y ∈ U.A.verts ×ˢ Pr ∧
  Weak P Γ coord N U.M B R' L C x.1 y.1 x.2 y.2 (U.current x.1) (U.current y.1)

def Ready (U : State D P Γ) (Pr : Finset ℕ) (coord : G → Fin d → ℝ) (N : ℕ)
    (ρ B R' L : ℝ) (k : ℕ) :=
  ∀ J ⊆ Pr, k < J.card → Setting P Γ coord N U.M ρ B R' L k J

theorem flipEdge (he : Edge P Γ M p q E X Y) : Edge P Γ M q p E⁻¹ Y X := by
  obtain ⟨hp,hq,v,hv,h⟩ := he
  refine ⟨hq,hp,v⁻¹,(valid P Γ M).inv_mem hv,?_⟩
  rw [h]
  group

end
end Liouville.Tower.Closure
