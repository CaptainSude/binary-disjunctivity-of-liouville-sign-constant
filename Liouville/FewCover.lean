import Liouville.SeparatedWindows
namespace Liouville.Sliding
open Finset Filter Topology Fit
noncomputable section

theorem local_change {H x : ℕ} {f g : Row} {ε : ℝ} (h : ∀ i < H, |f i-g i| ≤ ε) :
    |localSum H x f - localSum H x g| ≤ ε*H := by
  rw [localSum,localSum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  have hs (i : ℕ) (hi : i ∈ range H) :
      |sign (x+1+i)*f i - sign (x+1+i)*g i| ≤ ε := by
    rw [← mul_sub,abs_mul,Residues.sign_abs,one_mul]
    exact h _ (mem_range.mp hi)
  simpa [mul_comm] using sum_le_sum (s := range H) hs

theorem Few.cover {F : Set Row}
    (h : ∀ ε : ℝ, 0 < ε → ∃ L : ℕ, 0 < L ∧ ∃ G : Fin L → Set Row,
      (∀ j, Few (G j)) ∧ ∀ f ∈ F, ∃ j, ∃ g ∈ G j, ∀ i, |f i-g i| ≤ ε) : Few F := by
  classical
  intro A η δ he hd
  obtain ⟨L,hL,G,hG,hf⟩ := h _ (half_pos he)
  have hb : ∀ᶠ n in atTop, ∀ j : Fin L, ∀ S : Finset ℕ, Spaced (A.X n) (A.H n) S →
      (∀ x ∈ S, Hit (G j) (A.H n) (η/2) x) → (S.card:ℝ)*A.H n ≤ δ/L*A.X n :=
    eventually_all.mpr fun j => hG j A _ _ (half_pos he) (by positivity)
  filter_upwards [hb] with n hn
  intro S hs hhit
  let T := fun j => S.filter (Hit (G j) (A.H n) (η/2))
  have hu : S ⊆ univ.biUnion T := by
    intro x hx
    obtain ⟨f,hm,ht⟩ := hhit x hx
    obtain ⟨j,g,hg,ha⟩ := hf f hm
    refine mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨hx,g,hg,?_⟩⟩
    have hh := local_change (H := A.H n) (x := x) (fun i _ => ha i)
    linarith [abs_sub_abs_le_abs_sub (localSum (A.H n) x f) (localSum (A.H n) x g)]
  have hc := (card_le_card hu).trans card_biUnion_le
  have ht := sum_le_sum (s := univ) (fun j _ => hn j (T j)
    (hs.sub (filter_subset _ _)) (fun _ hy => (mem_filter.mp hy).2))
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (Nat.cast_nonneg (α := ℝ) (A.H n))).trans
  rw [Nat.cast_sum,sum_mul]
  apply ht.trans
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,mul_div_cancel₀ _ (by positivity)]

attribute [local instance] OrbitCharts.metric OrbitCharts.compact OrbitCharts.inhabitedY

def fixedRows (C : OrbitCharts) (f : C.Y → ℝ) : Set Row :=
  {g | ∃ p ∈ C.paths, g = f ∘ p}

theorem few_observables (C : OrbitCharts) {K : ℝ} (hk : 0 ≤ K)
    (h : ∀ f, Observable K f → Few (fixedRows C f)) : Few (C.family K) := by
  apply Few.cover
  intro ε he
  obtain ⟨L,hl,F,hF,ha⟩ := observation_net (Y := C.Y) hk he
  refine ⟨L,hl,fun j => fixedRows C (F j),fun j => h _ (hF j),?_⟩
  rintro _ ⟨p,hp,f,hf,rfl⟩
  obtain ⟨j,hj⟩ := ha f hf
  exact ⟨j,_,⟨p,hp,rfl⟩,fun i => by rw [abs_sub_comm]; exact hj _⟩

end
end Liouville.Sliding
