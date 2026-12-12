import Liouville.KernelLayers
namespace Liouville.Subgrid
open Finset Interval
noncomputable section
variable {k d : ℕ} {G : Type} [Group G] {I : Type}

def coordinateGroup (I : Type) (H : Subgroup G) : Subgroup (I → G) where
  carrier := {g | ∀ i, g i ∈ H}
  one_mem' := fun _ => H.one_mem
  mul_mem' := fun ha hb i => H.mul_mem (ha i) (hb i)
  inv_mem' := fun ha i => H.inv_mem (ha i)

def System.tuplePaths (S : System k G) (I : Type) : Subgroup (Path k (I → G)) where
  carrier := {g | ∀ i, (fun x => g x i) ∈ S.paths}
  one_mem' := fun _ => S.paths.one_mem
  mul_mem' := fun ha hb i => S.paths.mul_mem (ha i) (hb i)
  inv_mem' := fun ha i => S.paths.inv_mem (ha i)

def System.power (S : System k G) (I : Type) [Fintype I] : System k (I → G) where
  lattice := coordinateGroup I S.lattice
  paths := S.tuplePaths I
  const g i := S.const (g i)
  change g hg y m hm i := S.change (fun n => g n i) (hg i) y m hm
  tests := {ψ | ∃ φ : I → G → ℝ, (∀ i, φ i ∈ S.tests) ∧ ψ = fun x => ∏ i, φ i (x i)}
  bounded := by
    rintro _ ⟨φ,hφ,rfl⟩ x
    exact unit_prod _ (fun i => S.bounded _ (hφ i) _)
  invariant := by
    rintro _ ⟨φ,hφ,rfl⟩ x γ hγ
    exact prod_congr rfl (fun i _ => S.invariant _ (hφ i) _ _ (hγ i))

theorem word_eval (g : Path k (I → G)) (l : List (Fin k → ℕ)) (x : Fin k → ℕ) (i : I) :
    diffWord l g x i = diffWord l (fun y => g y i) x := by
  induction l generalizing g with
  | nil => rfl
  | cons h l ih =>
    rw [diffWord,diffWord,ih]
    rfl

variable {S : System k G}

def Layers.power (P : Layers S) (I : Type) [Fintype I] : Layers (S.power I) where
  group n := coordinateGroup I (P.group n)
  decreasing := fun _ _ hn _ h i => P.decreasing hn (h i)
  paths := by
    intro g
    change (∀ i, (fun x => g x i) ∈ S.paths) ↔
      ∀ l x i, diffWord l g x i ∈ P.group l.length
    simp only [P.paths,word_eval]
    exact ⟨fun h l x i => h i l x,fun h i l x => h l x i⟩

def rowWord : List ℕ → (ℕ → G) → ℕ → G
  | [], g => g
  | h :: l, g => rowWord l (fun n => g (n+h) * (g n)⁻¹)

def Layers.rows (P : Layers S) : Set (ℕ → ℝ) :=
  {f | ∃ g : ℕ → G, (∀ l n, rowWord l g n ∈ P.group l.length) ∧
    ∃ φ ∈ S.tests, f = fun n => φ (g n)}

theorem word_pull (g : ℕ → G) (A : Vertex d) (l : List (Fin (d+1) → ℕ)) (n : Fin (d+1) → ℕ) :
    diffWord l (fun x => g (linearIndex A x)) n =
      rowWord (l.map (linearIndex A)) g (linearIndex A n) := by
  induction l generalizing g with
  | nil => rfl
  | cons h l ih =>
    have he (x : Fin (d+1) → ℕ) : linearIndex A (x+h) = linearIndex A x + linearIndex A h := by
      simp only [linearIndex,Pi.add_apply,sum_add_distrib]
      omega
    rw [diffWord,List.map_cons,rowWord,← ih]
    simp_rw [he]

theorem Layers.pull {S : System (d+1) G} (P : Layers S) (A : Vertex d)
    {f : ℕ → ℝ} (hf : f ∈ P.rows) : (fun n => f (linearIndex A n)) ∈ S.family := by
  obtain ⟨g,hg,φ,hφ,rfl⟩ := hf
  refine ⟨fun n => g (linearIndex A n),?_,φ,hφ,rfl⟩
  rw [P.paths]
  intro l n
  rw [word_pull]
  simpa only [List.length_map] using hg (l.map (linearIndex A)) (linearIndex A n)

theorem Layers.cover {S : System (d+1) G} (P : Layers S) {O Q : OrbitClass}
    (ho : O.family ⊆ P.rows) (hq : Q.family ⊆ P.rows) :
    orbitTests d O Q ⊆ (S.power (Vertex d)).family := by
  rintro _ ⟨W,hW,rfl⟩
  choose g hg φ hφ he using fun A => P.pull A ((hW A).elim (fun h => ho h) (fun h => hq h))
  refine ⟨fun n A => g A n,hg,_,⟨φ,hφ,rfl⟩,?_⟩
  funext n
  exact prod_congr rfl (fun A _ => congrFun (he A) n)

end
end Liouville.Subgrid
