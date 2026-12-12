import Liouville.DegreeSplit
namespace Liouville.Subgrid
open Interval
noncomputable section
variable {G : Type} [Group G] {k : ℕ}

abbrev Path (k : ℕ) (G : Type) := (Fin k → ℕ) → G

structure System (k : ℕ) (G : Type) [Group G] where
  lattice : Subgroup G
  paths : Subgroup (Path k G)
  const : ∀ c : G, (fun _ => c) ∈ paths
  change : ∀ g ∈ paths, ∀ y : Fin k → ℕ, ∀ m : ℕ, 0 < m →
    (fun n => g (fun i => y i + m*n i)) ∈ paths
  tests : Set (G → ℝ)
  bounded : ∀ φ ∈ tests, ∀ x, |φ x| ≤ 1
  invariant : ∀ φ ∈ tests, ∀ x γ, γ ∈ lattice → φ (x*γ) = φ x

namespace System
variable (S : System k G)

def family : Set (BoxTest k) :=
  {F | ∃ g ∈ S.paths, ∃ φ ∈ S.tests, F = fun n => φ (g n)}

theorem unit (F) (hf : F ∈ S.family) (x) : |F x| ≤ 1 := by
  obtain ⟨g,_,φ,hφ,rfl⟩ := hf
  exact S.bounded φ hφ _

theorem stable : Progressions S.family := by
  intro F hf y m hm
  obtain ⟨g,hg,φ,hφ,rfl⟩ := hf
  exact ⟨_,S.change g hg y m hm,φ,hφ,rfl⟩

def restrictPaths (H : Subgroup G) : Subgroup (Path k H) where
  carrier := {g | (fun n => (g n:G)) ∈ S.paths}
  one_mem' := S.const 1
  mul_mem' := fun {g h} hg hh => S.paths.mul_mem
    (show (fun n => (g n:G)) ∈ S.paths from hg) (show (fun n => (h n:G)) ∈ S.paths from hh)
  inv_mem' := fun {g} hg => S.paths.inv_mem (show (fun n => (g n:G)) ∈ S.paths from hg)

def lower (D : Direction G) (m : ℕ) : System k D.kernel where
  lattice := S.lattice.comap D.kernel.subtype
  paths := S.restrictPaths D.kernel
  const c := S.const c.val
  change g hg y r hr := S.change (fun n => (g n:G)) hg y r hr
  tests := {ψ | ∃ φ ∈ S.tests, ∃ t : ℝ, 0 ≤ t ∧ t < m ∧
    ψ = fun h : D.kernel => φ (D.line t * h.val)}
  bounded := by
    rintro _ ⟨φ,hφ,t,_,_,rfl⟩ x
    exact S.bounded φ hφ _
  invariant := by
    rintro _ ⟨φ,hφ,t,_,_,rfl⟩ x γ hγ
    change φ (D.line t * (x.val * γ.val)) = _
    rw [← mul_assoc,S.invariant φ hφ _ γ.val hγ]

theorem conjugate_path (c : G) {g : Path k G} (hg : g ∈ S.paths) :
    (fun n => Direction.conjugate c (g n)) ∈ S.paths :=
  S.paths.mul_mem (S.paths.mul_mem (S.const c⁻¹) hg) (S.const c)

theorem bounded_translate (D : Direction G) {m : ℕ} (hm : 0 < m)
    (hp : D.line m ∈ S.lattice) {φ : G → ℝ} (hφ : φ ∈ S.tests)
    {g : Path k G} (hg : g ∈ S.paths) (hker : ∀ n, g n ∈ D.kernel) (t : ℝ) :
    (fun n => φ (D.line t * g n)) ∈ (S.lower D m).family := by
  let l := ⌊t / m⌋
  let u := t - (m:ℝ)*l
  have hpos : 0 < (m:ℝ) := by exact_mod_cast hm
  have hu : 0 ≤ u := sub_nonneg.mpr (by
    rw [mul_comm]
    exact (le_div_iff₀ hpos).mp (Int.floor_le _))
  have hv : u < m := by
    have hh : t < ((l:ℝ)+1)*m := (div_lt_iff₀ hpos).mp (Int.lt_floor_add_one _)
    unfold u
    linarith
  let c := D.line ((m:ℝ)*l)
  have hc : c ∈ S.lattice := by
    simpa only [c,Int.cast_natCast] using D.multiples S.lattice (m:ℤ)
      (by simpa only [Int.cast_natCast] using hp) l
  have hk (n) : Direction.conjugate c⁻¹ (g n) ∈ D.kernel := by
    change D.χ _ = 0
    have h : D.χ (g n) = 0 := hker n
    rw [Direction.conjugate,D.add,D.add,D.neg,h]
    ring
  let v := fun n => (⟨_,hk n⟩ : D.kernel)
  refine ⟨v,S.conjugate_path c⁻¹ hg,_,⟨φ,hφ,u,hu,hv,rfl⟩,?_⟩
  funext n
  change φ (D.line t * g n) = φ (D.line u * Direction.conjugate c⁻¹ (g n))
  have he : D.line t = D.line u * c := by
    unfold c
    rw [← D.mul,show u + (m:ℝ)*l = t by unfold u; ring]
  rw [he,Direction.conjugate,inv_inv,← mul_assoc,← mul_assoc]
  exact (S.invariant φ hφ _ _ (S.lattice.inv_mem hc)).symm

end System
end
end Liouville.Subgrid
