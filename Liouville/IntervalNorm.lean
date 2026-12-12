import Liouville.InitialCube
namespace Liouville.Residues.Cyclic
open Filter
noncomputable section

variable {G : Type} [Fintype G] [CommRing G]

theorem cube_scale (k : ℕ) (c : ℝ) (f : G → ℝ) :
    cube k (fun q => c*f q) = c^(2^k) * cube k f := by
  induction k generalizing c f with
  | zero => simp [cube,mul_avg]
  | succ k ih =>
    rw [cube,cube,mul_avg]
    congr 1
    funext h
    simp_rw [mul_mul_mul_comm c _ c]
    rw [ih,pow_succ',pow_mul,sq]

theorem cube_unit (k : ℕ) (f : G → ℝ) (h : ∀ q, |f q| ≤ 1) : cube k f ≤ 1 := by
  induction k generalizing f with
  | zero =>
    rw [cube]
    exact (mono (g := fun _ => 1) fun q => (le_abs_self _).trans (h q)).trans_eq (avg_const _)
  | succ k ih =>
    rw [cube]
    exact (mono (g := fun _ => 1) fun a => ih _ (fun q => small_mul (h q) (h (q+a)))).trans_eq
      (avg_const _)

def IntervalUniform (k L W : ℕ) (t : ℝ) : Prop :=
  ∃ N : ℕ, ∃ _ : NeZero N, k*L ≤ N ∧ N ≤ (20*k)*L ∧
    cube k (pad L (fun q => discrepancy W (1+q)) : ZMod N → ℝ) ≤
    t^(2^k) * cube k (pad L (fun _ => 1) : ZMod N → ℝ)

theorem to_initial {k L W : ℕ} {δ : ℝ} (hk : 0 < k) (hl : 0 < L) (hd : 0 ≤ δ)
    (hu : IntervalUniform k L W (δ / (20*k:ℝ)^2)) : InitialCube k L W δ := by
  obtain ⟨N,nz,hn,hh,h⟩ := hu
  refine ⟨N,nz,hn,?_⟩
  have hn' : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  let f := fun q => discrepancy W (1+q)
  have eq : (pad L (fun q => discrepancy W (1+q)/L) : ZMod N → ℝ) =
      fun q => (1/(L:ℝ))*pad L f q := by
    funext q
    unfold pad f
    split <;> ring
  have h1 := cube_unit k (pad L (fun _ => 1) : ZMod N → ℝ)
    (fun q => by unfold pad; split <;> simp)
  have h2 : cube k (pad L f : ZMod N → ℝ) ≤ (δ / (20*k:ℝ)^2)^(2^k) :=
    h.trans (mul_le_of_le_one_right (by positivity) h1)
  unfold SmallCube
  rw [eq,cube_scale]
  refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have hh' : (N:ℝ) ≤ 20*k*L := by exact_mod_cast hh
  have hb := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn'.le hh' 2) hd
  field_simp
  linarith

end
end Liouville.Residues.Cyclic
