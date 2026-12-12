import Liouville.StrideDirect
namespace Liouville.Interval
open Fit Finset Residues Subgrid
noncomputable section
variable {a ε C τ : ℝ} {x T d q : ℕ}

def cubeMean (d : ℕ) {L : ℕ} (f : Fin L → ℝ) :=
  diagonal d f / Fintype.card (Box d L)

def Compare (s : Finset (Band a x)) (T d : ℕ) (f : Row) (τ : ℝ) :=
  ∀ j : Index x T, Nonempty (Comparison (prime s) (weight s)
    (fun i => |cubeMean d (subrow j (prime s i) f) -
      cubeMean d (restrict T (j.val*T-1) f)|) (τ^(2^d)))

def OnStrides (s : Finset (Band a x)) (T d : ℕ) (g : Row) (ε C : ℝ) :=
  ∀ (j : Index x T) (i : s),
    Direct d (size j (prime s i)) (shiftRow j (prime s i) g) ε C

def Ready {m : ℕ} (S : Tiles m) (f : Row) (b ε C τ B : ℝ) : Prop :=
  match m, S with
  | 0, _ => False
  | _+1, S => Nonempty (Grid S f b ε C τ B)

theorem ready_aux (s : Finset (Band a x)) (hx : 2 ≤ x) (ht : 0 < T)
    (hz : 0 < bandMass a x) (hq : 4 ≤ q) (hτ : 0 < τ)
    (hw : T*(5*(budget q/τ)) ≤ ((x:ℝ)+1)*τ)
    (f g : Row) (hf : power x q f ≤ residualCost q)
    (hv : power x 4 (groupLift s g) ≤ powerCost 4)
    (ho : power x 2 (groupLift s (fun _ => 1)) ≤ powerCost 2)
    (m : ℕ) (hm : 0 < m) (D : LocalModel (layout hx T) m)
    (r : Index x T → s → ℝ) (hr : ∀ j i, 0 ≤ r j i)
    (hcomp : ∀ j, Nonempty (Comparison (prime s) (weight s)
      (fun i => |r j i ^ m - D.base j f ^ m|) (τ^m)))
    (hdir : ∀ j i, |trace s hx f g j i| ≤
      ε*(1 + trace s hx (fun t => f t^2) (fun _ => 1) j i) + C*r j i) :
    Ready D.tiles f (meanOn x (fun t => f t * groupLift s g t)) ε C τ (budget q) := by
  cases m with
  | zero => omega
  | succ m =>
    exact ⟨{
      I := s
      fi := inferInstance
      p := prime s
      w := weight s
      hw := weight_pos s hz
      wp := weight_sum s hz
      restricted := r
      pos := hr
      compare := fun j => (hcomp j).some
      energy := trace s hx (fun t => f t^2) (fun _ => 1)
      bound := total_energy s hx hz hq f hf ho
      response := trace s hx f g
      direct := hdir
      link := response_link s hx ht hz hq hτ hw f g hf hv }⟩

theorem ready (s : Finset (Band a x)) (hx : 2 ≤ x) (ht : 0 < T) (hd : 0 < d)
    (Z : Catalog) (hz : 0 < bandMass a x) (hq : 4 ≤ q) (hτ : 0 < τ)
    (hw : T*(5*(budget q/τ)) ≤ ((x:ℝ)+1)*τ) (hs : strideCap a x ≤ T)
    (f g : Row) (hf : power x q f ≤ residualCost q)
    (hv : power x 4 (groupLift s g) ≤ powerCost 4)
    (ho : power x 2 (groupLift s (fun _ => 1)) ≤ powerCost 2)
    (he : 0 < ε) (hc : 0 ≤ C) (hdir : OnStrides s T d g (ε/2) C)
    (hcomp : Compare s T d f τ) :
    Ready (Z.localModel hx ht hd).tiles f (meanOn x (fun t => f t * groupLift s g t))
      ε (2*C) τ (budget q) := by
  apply ready_aux s hx ht hz hq hτ hw f g hf hv ho _ (by positivity) _
    (fun j i => gridNorm d j (prime s i) f) (fun _ _ => gauge_pos hd _)
  · intro j
    change Nonempty (Comparison _ _ (fun i => |gauge d (subrow j (prime s i) f) ^ (2^d) -
      gauge d (restrict T (j.val*T-1) f) ^ (2^d)|) _)
    simp_rw [gauge_power hd]
    exact hcomp j
  exact fun j i => direct_trace s hx hd he hc j i ((band_le_cap i.val).trans hs) f g (hdir j i)

end
end Liouville.Interval
