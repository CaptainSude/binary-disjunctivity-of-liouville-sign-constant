import Liouville.LaunchBase
namespace Liouville.Launch
open Finset Sliding Fit NilCatalog
noncomputable section
variable {d : ℕ}

def extend (T : Test d) {q : ℕ} (hq : 0 < q) : Test d :=
  { T with q := q*T.q, period := Nat.mul_pos hq T.period }

/-- Absorb a periodic weight into the mask, preserving its bound and the
threshold of the original test. -/
theorem mismatch_mul (T : Test d) {q : ℕ} (hq : 0 < q) {x H : ℕ} {f v : ℕ → ℝ}
    (hv : ∀ n, |v n| ≤ 1) (hp : ∀ n m, n%q = m%q → v n = v m)
    (hm : mismatch T (fun n => f n*v n) x H) : mismatch (extend T hq) f x H := by
  obtain ⟨g,⟨F,hF,u,hu,w,hw,hper,rfl⟩,a,b,ha,hb,h⟩ := hm
  let z (i : ℕ) := v (x+1+i)*w i
  have hz (i : ℕ) : |z i| ≤ 1 := by
    unfold z
    rw [abs_mul]
    exact mul_le_one₀ (hv _) (abs_nonneg _) (hw _)
  have ht (i j : ℕ) (he : i%(q*T.q) = j%(q*T.q)) : z i = z j := by
    have h₁ := Nat.ModEq.of_dvd (dvd_mul_right q T.q) he
    have h₂ := Nat.ModEq.of_dvd (dvd_mul_left T.q q) he
    exact congrArg₂ (· * ·) (hp _ _ (h₁.add_left (x+1))) (hper _ _ h₂)
  refine ⟨(F ∘ u) * z,⟨F,hF,u,hu,z,hz,ht,rfl⟩,a,b,ha,hb,?_⟩
  have he : (∑ i ∈ Ico a b, f (x+1+i)*((F ∘ u) * z) i) =
      ∑ i ∈ Ico a b, f (x+1+i)*v (x+1+i)*((F ∘ u)*w) i := by
    apply sum_congr rfl
    intro i _
    simp only [Pi.mul_apply,z]
    ring
  rw [he]
  exact h

/-- Express a mask in the residue classes of the absolute argument,
undoing the translation of the short interval. -/
theorem rows {A : OrbitCharts} {f : A.Y → ℝ} {x q : ℕ} (hq : 0 < q) {g : Row}
    (hg : g ∈ masked A f q) :
    ∃ u ∈ A.paths, ∃ v : ℕ → ℝ, (∀ j, |v j| ≤ 1) ∧
      ∀ j, g j = v ((x+1+j)%q)*f (u j) := by
  obtain ⟨u,hu,w,hw,hper,rfl⟩ := hg
  let a := q - ((x+1)%q)
  have ha : (a + (x+1)) % q = 0 := by
    rw [← Nat.add_mod_mod]
    unfold a
    rw [Nat.sub_add_cancel (Nat.mod_lt _ hq).le,Nat.mod_self]
  refine ⟨u,hu,fun n => w (a+n),fun _ => hw _,?_⟩
  intro j
  have he : (a + (x+1+j)%q) % q = j%q := by
    rw [Nat.add_mod_mod,← Nat.add_assoc,← Nat.mod_add_mod,ha,zero_add]
  exact (mul_comm (f (u j)) (w j)).trans (congrArg (· * f (u j)) (hper _ _ he).symm)
end
end Liouville.Launch
