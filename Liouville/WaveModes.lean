import Liouville.WaveClock
import Liouville.WaveStone
namespace Liouville.Abelian
open Finset Sliding Fit Collision
noncomputable section

variable {b q m x H : ℕ} {Y R L U η : ℝ}

def residue (hq : 0 < q) (t : ℕ) : Fin q := ⟨t%q,Nat.mod_lt _ hq⟩

theorem Wave.expand (P : Wave b) (Y c : ℝ) (w : Fin b → ℝ)
    (a : Fin q → ℝ → Fin b → ℝ) (p : Fin q → ℝ) (hq : 0 < q) (x i : ℕ) :
    (∑ r : Fin q, ∑ e : Bool, p r * P.weight Y c w (a r) x e i *
      (P.tone Y w r e).value (x+1+i)) =
      p (residue hq (x+1+i)) * P.val (a (residue hq (x+1+i)) (clock Y c x i)) := by
  rw [sum_eq_single (residue hq (x+1+i))]
  · simp only [weight,tone,Tone.value,residue,if_true]
    simp only [mul_assoc (p _) _ _]
    rw [← mul_sum,two_cos]
    unfold phase val
    congr 3
    ring
  · intro r _ hr
    have hn : (x+1+i)%q ≠ r.val := fun h => hr (Fin.ext h.symm)
    simp [tone,Tone.value,hn]
  simp

abbrev Index (m q : ℕ) := Fin m × Fin q × Bool

def enumModes (m q : ℕ) := (Fintype.equivFin (Index m q)).symm

def tones (P : Fin m → Wave b) (q : ℕ) (Y : ℝ) (w : Fin b → ℝ) :=
  fun j => let k := enumModes m q j; (P k.1).tone Y w k.2.1 k.2.2

def Budget (P : Fin m → Wave b) (U : ℝ) :=
  ∀ i, |(P i).amp| ≤ U ∧ ∀ j, |(P i).freq j| ≤ U

theorem wave_budget (P : Fin m → Wave b) : ∃ U : ℝ, 0 < U ∧ Budget P U := by
  let W := fun i => |(P i).amp| + ∑ j, |(P i).freq j|
  have hn (i) : 0 ≤ W i := add_nonneg (abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)
  refine ⟨1+∑ i, W i,add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun i _ => hn i),?_⟩
  intro i
  have hh := single_le_sum (fun k _ => hn k) (mem_univ i)
  unfold W at *
  constructor
  · linarith [sum_nonneg (s := univ) (fun j _ => abs_nonneg ((P i).freq j))]
  intro j
  have hu := single_le_sum (s := univ) (fun k _ => abs_nonneg ((P i).freq k)) (mem_univ j)
  linarith [abs_nonneg (P i).amp]

theorem scale_cost {g : Row} {d : ℝ} (hd : |d| ≤ 1) :
    variationCost (fun i => d*g i) H ≤ variationCost g H := by
  unfold variationCost
  apply add_le_add
  · rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hd
  apply sum_le_sum
  intro i _
  rw [← mul_sub,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) hd

theorem resonance {P : Fin m → Wave b} {F : C(Point b, ℝ)} {w : Fin b → ℝ} {c : ℝ}
    {a : Fin q → ℝ → Fin b → ℝ} (hq : 0 < q) (hH : 0 < H) (hY : 0 ≤ Y)
    (hL : 0 ≤ L) (hp : Budget P U) {p : Fin q → ℝ} (hd : ∀ r, |p r| ≤ 1)
    (hF : ∀ u, |F (wrap u) - ∑ i, (P i).val u| ≤ η/2)
    (ha : ∀ r, TracksAt (a r) w R L) (hs : ∀ i < H, |clock Y c x i| ≤ R)
    (hf : η*H < |localSum H x (fun i =>
      p (residue hq (x+1+i)) * F (wrap (a (residue hq (x+1+i)) (clock Y c x i))))|) :
    Resonance (tones P q Y w) H x (U+U*(b*(U*L))*(2*R)) η := by
  let g := fun k : Index m q => fun i => p k.2.1 * (P k.1).weight Y c w (a k.2.1) x k.2.2 i
  refine ⟨_,fun j => g (enumModes m q j),hf,?_,?_⟩
  · intro j
    apply (scale_cost (hd _)).trans
    exact Wave.cost hY hH hL (hp _).1 (hp _).2 (ha _) hs _
  intro i hi
  let f := fun k : Index m q => g k i * ((P k.1).tone Y w k.2.1 k.2.2).value (x+1+i)
  have he : (∑ j, f (enumModes m q j)) = p (residue hq (x+1+i)) * ∑ j, (P j).val
      (a (residue hq (x+1+i)) (clock Y c x i)) := by
    rw [Equiv.sum_comp (enumModes m q) f,Fintype.sum_prod_type,mul_sum]
    apply sum_congr rfl
    intro j _
    rw [Fintype.sum_prod_type]
    exact (P j).expand Y c w a p hq x i
  change |p _ * F (wrap _) - ∑ j, f (enumModes m q j)| ≤ _
  rw [he,← mul_sub,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hd _)).trans (hF _)

end
end Liouville.Abelian
