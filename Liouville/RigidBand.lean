import Liouville.RigidTerminal
namespace Liouville.Tower.Priming
open Finset ClusterPack
open scoped Classical
noncomputable section
variable {G I : Type} [Group G] {Γ : Subgroup G} {h z : ℕ} {P : Subgroup (ℝ → G)}
  {A B d r K H J u n m N k Y : ℕ} {L C p b : ℝ} {D : Network ℝ I G} {X : State D P Γ}
  {R : Layer Γ h z} {Q : Finset ℕ} {bad : ℝ → Finset ℕ}
  {coord : G → Fin k → ℝ}

omit [Group G] in
theorem room_band (geo : Window D.vertices Q p Y) (hl : p^10 ≤ L)
    (hs : 16*(span d (2*B):ℝ) ≤ p^6) :
    ∃ A : ℕ, (∀ t ∈ Q, ∀ q ∈ Q, t*q ≤ A) ∧ Room A B d L := by
  refine ⟨⌊(2*p)^2⌋₊,?_,?_⟩
  · intro t ht q hq
    apply Nat.le_floor
    rw [Nat.cast_mul,sq]
    exact mul_le_mul (geo.band t ht).2 (geo.band q hq).2 (by positivity) (by
      have := geo.positive
      positivity)
  have h := Nat.floor_le (by positivity : 0 ≤ (2*p)^2)
  refine (mul_le_mul_of_nonneg_right (mul_self_le_mul_self (by positivity) h)
    (Nat.cast_nonneg _)).trans ?_
  calc
    _ = p^4*(16*(span d (2*B):ℝ)) := by ring
    _ ≤ p^4*p^6 := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = p^10 := by ring
    _ ≤ L := hl

def InjectiveEdges (D : Network ℝ I G) :=
  ∀ i ∈ D.edges, ∀ j ∈ D.edges, D.src i = D.src j → D.dst i = D.dst j →
        D.p i = D.p j → D.q i = D.q j → i = j

theorem band_screening (geo : Window D.vertices Q p Y)
    (hl : p^10 ≤ L) (hs : 16*(span d (2*B):ℝ) ≤ p^6)
    (hp : ∀ a ∈ Q, Nat.Prime a) (hq : ∀ i ∈ D.edges, D.p i ∈ Q)
    (hr : ∀ i ∈ D.edges, D.q i ∈ Q) (hu : InjectiveEdges D)
    (he : ∀ i ∈ D.edges, |D.p i * D.src i - D.q i * D.dst i| ≤ p/10)
    (hg : ∀ v ∈ D.vertices, R.Horizontal d (D.path v))
    (hx : ∀ v ∈ D.vertices, R.Aperiodic (D.path v) d B v L) :
    ∃ bad : ℝ → Finset ℕ, (∀ v, bad v ⊆ Q ∧ (bad v).card ≤ (2*B+1)^h*z) ∧
      D.edges.card ≤ (clean D bad).links.card + 2*D.vertices.card*Q.card*((2*B+1)^h*z) ∧
      Tests R (fun v => L*v) L d B Q D bad := by
  obtain ⟨A,hA,hR⟩ := room_band geo hl hs
  have hpos : 0 < L := (pow_pos geo.positive _).trans_le hl
  have sep : Separated D.vertices id :=
    fun x hx y hy he => le_of_not_gt (fun h => he (geo.separated x hx y hy h))
  have ho := ordered sep geo.positive (fun _ h => (geo.band _ h).1) hq hr he hu
  exact screen_vertices ho hp hA hR hg (fun v hv => (hx v hv).excludes hpos (hg v hv))

end
end Liouville.Tower.Priming
