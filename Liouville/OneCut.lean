import Liouville.SoftCut
namespace Liouville.Interval
open Fit Residues
noncomputable section
variable {O : OrbitClass} {g : Row} {H L T d x : ℕ}

theorem one_cut (hg : O.onTiles H g) (hp : 0 < H) (hl : L ≤ H) (u : ℕ) :
    ∃ c, ∃ a ∈ O.family, ∃ b ∈ O.family, ∀ t < L,
      g (u+t) = if t < c then a t else b (t-c) := by
  let q := u/H
  let r := u%H
  have he : q*H + r = u := by rw [Nat.mul_comm]; exact Nat.div_add_mod _ _
  have hr : r < H := Nat.mod_lt _ hp
  obtain ⟨v,hv,h₁⟩ := hg q
  obtain ⟨w,hw,h₂⟩ := hg (q+1)
  refine ⟨H-r,_,O.progression v hv r 1 one_pos,w,hw,fun t ht => ?_⟩
  split
  · rw [one_mul,← h₁ _ (by omega),← Nat.add_assoc,he]
  · rw [← h₂ _ (by omega),Nat.succ_mul]
    congr 1
    omega

def SmoothClass (d : ℕ) (O : OrbitClass) :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
    ∀ L c, ∀ a ∈ O.family, ∀ b ∈ O.family,
      SmoothDirect d L (soften L c (cutWidth ε) a b) (ε/2) C

theorem size_le {p : ℕ} (j : Index x T) (hp : 0 < p) (ht : T ≤ p*H) :
    size j p ≤ H := by
  let u := j.val*T-1
  have h := Nat.div_le_div_right (c := p) (Nat.add_le_add_left ht u)
  rw [Nat.add_mul_div_left _ _ hp] at h
  change (u+T)/p-u/p ≤ H
  omega

theorem SmoothClass.strides {a : ℝ} (h : SmoothClass d O) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x T H, 0 < H → ∀ s : Finset (Band a x),
      (∀ i : s, T ≤ prime s i * H) → ∀ g, O.onTiles H g → OnStrides s T d g ε C := by
  obtain ⟨C,hc,hD⟩ := h ε he
  refine ⟨C,hc,fun x T H hp s ht g hg j i => ?_⟩
  let p := prime s i
  have hl := size_le j (prime_pos s i) (ht i)
  obtain ⟨c,v,hv,w,hw,heq⟩ := one_cut hg hp hl (offset j p+1)
  have eq : ∀ t < size j p, shiftRow j p g t = if t < c then v t else w (t-c) := by
    intro t h'
    rw [← heq t h',shiftRow,Nat.add_right_comm]
  exact smooth_to_direct he (soft_mean he c (O.bounded v hv) (O.bounded w hw) eq)
    (hD _ _ v hv w hw)

end
end Liouville.Interval
