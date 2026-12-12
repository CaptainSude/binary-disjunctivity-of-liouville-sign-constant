import Liouville.StrongClosureNet
namespace Liouville.Tower.Closure
open Finset
noncomputable section
variable {G : Type} [Group G] {Γ : Subgroup G} {P : Subgroup (ℝ → G)}
variable {N d M a b p q r s : ℕ} {ρ B t L : ℝ} {coord : G → Fin d → ℝ}
variable {X Y Z E F R S : ℝ → G}

structure Witness (P : Subgroup (ℝ → G)) (Γ : Subgroup G) (M a : ℕ)
    (X Y E R : ℝ → G) : Prop where
  rel : X = E*Y*R
  path : R ∈ P
  integral : R ∈ lattice Γ (1/M*a)

theorem coincidence (hinj : Function.Injective coord) (disc : Discrete Γ coord B ρ)
    (hm : 0 < M) (ha : 0 < a) (hb : 0 < b)
    (he : Regular coord N B ρ t L E) (hf : Regular coord N B ρ t L F)
    (h₁ : Witness P Γ M a X Y E R) (h₂ : Witness P Γ M b X Y F S)
    (hc : ∀ i, |coord (E t) i - coord (F t) i| < ρ/2)
    (hl : 1/(M:ℝ)*a*b*(N+1) ≤ L) : E = F ∧ R = S := by
  have hi := subgrid Γ (1/M*a) b h₁.integral
  have hj := subgrid Γ (1/M*b) a h₂.integral
  rw [mul_right_comm] at hj
  have hp : 0 < 1/(M:ℝ)*a*b := by positivity
  have h : E = F := by
    apply Poly.equal (t:=t) hinj he.poly hf.poly hp
    intro x hx
    obtain ⟨⟨n,hn⟩,hbound⟩ := tests_mem hp hx
    have hu := hbound.trans hl
    have hu₁ : R x ∈ Γ := by rw [hn]; exact hi n
    have hu₂ : S x ∈ Γ := by rw [hn]; exact hj n
    have hxy : E x * Y x * R x = F x * Y x * S x :=
      congrFun (h₁.rel.symm.trans h₂.rel) x
    apply disc _ _ (Y x) (he.box x hu) (hf.box x hu) _ (conjugate hxy hu₁ hu₂)
    intro i
    obtain ⟨ha₁,ha₂⟩ := abs_le.mp (he.slow x hu i)
    obtain ⟨hb₁,hb₂⟩ := abs_le.mp (hf.slow x hu i)
    obtain ⟨hc₁,hc₂⟩ := abs_lt.mp (hc i)
    rw [abs_lt]
    constructor <;> linarith
  refine ⟨h,?_⟩
  have hxy := h₁.rel.symm.trans h₂.rel
  rw [h] at hxy
  exact mul_left_cancel hxy

def Threshold (d : ℕ) (B ρ : ℝ) (K : ℕ) :=
  ∀ (J : Finset ℕ) (f : ℕ → Fin d → ℝ), K < J.card →
      (∀ a ∈ J, ∀ i, |f a i| ≤ B) →
      ∃ a ∈ J, ∃ b ∈ J, a ≠ b ∧ ∀ i, |f a i - f b i| < ρ/2

theorem threshold_exists (d : ℕ) (B : ℝ) (hr : 0 < ρ) : ∃ K, Threshold d B ρ K :=
  close_pair d B hr

theorem Threshold.descend {K : ℕ} (hK : Threshold d B ρ K) (H : System P Γ)
    (hinj : Function.Injective coord) (disc : Discrete Γ coord B ρ)
    (hm : 0 < M) (N : ℕ) (t : ℝ) (hL : 0 ≤ L) :
    ∀ (J : Finset ℕ) (X Y : ℝ → G) (Good : (ℝ → G) → Prop), K < J.card →
      (∀ a ∈ J, a.Prime) →
      (∀ a ∈ J, ∀ b ∈ J, 1/(M:ℝ)*a*b*(N+1) ≤ L) →
      (∀ a ∈ J, ∃ E R, Witness P Γ M a X Y E R ∧ Regular coord N B ρ t L E ∧ Good E) →
      ∃ E, Good E ∧ ∃ R ∈ valid P Γ M, X = E*Y*R := by
  intro J X Y Good hj hp hl h
  choose! A U hu hreg hgood using h
  obtain ⟨a,ha,b,hb,hne,hc⟩ := hK J (fun a => coord (A a t)) hj
    (fun a ha => (hreg a ha).box t (by simpa using hL))
  have hg := hp a ha
  have hf := hp b hb
  obtain ⟨_,he⟩ := coincidence hinj disc hm hg.pos hf.pos
    (hreg a ha) (hreg b hb) (hu a ha) (hu b hb) hc (hl a ha b hb)
  refine ⟨A a,hgood a ha,U a,⟨(hu a ha).path,?_⟩,(hu a ha).rel⟩
  exact H.charts.intersect (hu a ha).path (by positivity : 0 < 1/(M:ℝ))
    hg.pos hf.pos ((Nat.coprime_primes hg hf).mpr hne) (hu a ha).integral
      (by rw [he]; exact (hu b hb).integral)
end
end Liouville.Tower.Closure
