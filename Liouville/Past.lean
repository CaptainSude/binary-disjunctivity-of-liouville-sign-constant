import Liouville.Profile
import Liouville.RemoteRate

namespace Liouville.Residues
open Finset Filter Topology
noncomputable section

def miss (u v : Label) : ℝ := if u = v then 0 else 1

/-- One site, arbitrary distance into the past. The finite predictor is
fixed before the harmonic sample tends to infinity. -/
def PastApprox (X : ℕ → ℕ) (d : ℕ → ℕ → Label) :=
  ∀ δ : ℝ, 0 < δ → ∀ gap : ℕ, ∃ (k : ℕ) (f : Signs k → Label),
    ∀ᶠ n in atTop, weightedSum (X n) ((X n)^2)
      (fun j => miss (f (earlier 0 k gap j)) (d n j)) ≤ mass (X n) ((X n)^2) * δ

variable {X : ℕ → ℕ} {d : ℕ → ℕ → Label}

theorem shift_miss (hx : Tendsto X atTop atTop) {δ : ℝ} (hd : 0 < δ)
    {v : ℕ → Label} (hv : ∀ᶠ n in atTop, weightedSum (X n) ((X n)^2)
      (fun j => miss (v j) (d n j)) ≤ mass (X n) ((X n)^2) * δ) (i : ℕ) :
    ∀ᶠ n in atTop, weightedSum (X n) ((X n)^2)
      (fun j => miss (v (j+i)) (d n (j+i))) ≤ mass (X n) ((X n)^2) * (2*δ) := by
  have ht : Tendsto (fun n => 1/((X n:ℝ)+1) * ((2*i:ℕ):ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hx).mul_const ((2*i:ℕ):ℝ)
  filter_upwards [hv,hx.eventually (eventually_ge_atTop 2),
    (tendsto_order.mp ht).2 (δ/2) (by positivity)] with n hn hn' he
  have h := shift_bound (fun j => miss (v j) (d n j))
    (by intro j; dsimp only [miss]; split <;> norm_num) (X n) ((X n)^2) i
  linarith [(abs_le.mp h).2,mul_le_mul_of_nonneg_right (harm_lower hn') hd.le]

def localPredict {r : ℕ} (f : Signs r → Label) (a : ℕ)
    (w : Signs (a+2*r)) : Block a :=
  fun i => f (fun j => w ⟨i.val+j.val,by omega⟩)

theorem local_read {r : ℕ} (f : Signs r → Label) (a n : ℕ) (i : Fin a) :
    localPredict f a (history (a+r) (a+2*r) n) i =
      f (earlier 0 r 0 (n+i.val)) := by
  unfold localPredict history earlier
  apply congrArg f
  funext j
  dsimp only
  congr 1
  omega

def distantPredict {a p : ℕ} (k : Fin a → ℕ) (hk : ∀ i, k i ≤ p)
    (f : ∀ i, Signs (k i) → Label) (w : Signs p) : Block a :=
  fun i => f i (fun j => w ⟨p-k i+j.val,by have := hk i; omega⟩)

theorem distant_read {a p : ℕ} (k : Fin a → ℕ) (hk : ∀ i, k i ≤ p)
    (f : ∀ i, Signs (k i) → Label) (r n : ℕ) (i : Fin a) :
    distantPredict k hk f (earlier (a+r) p (a+2*r) n) i =
      f i (earlier 0 (k i) (r+i.val) (n+i.val)) := by
  unfold distantPredict earlier
  apply congrArg (f i)
  funext j
  dsimp only
  congr 1
  have := hk i
  omega

theorem block_misses {a x y : ℕ} {e : ℝ} (v w : ℕ → Block a) (u : ℕ → Label)
    (hp : 0 < mass x y)
    (hv : ∀ i : Fin a, weightedSum x y (fun j => miss (v j i) (u (j+i.val))) ≤
      mass x y * (2*(e/4)))
    (hw : ∀ i : Fin a, weightedSum x y (fun j => miss (w j i) (u (j+i.val))) ≤
      mass x y * (2*(e/4))) :
    pairErrors x y (labels u a) v w ≤ a*e := by
  unfold pairErrors
  apply (div_le_iff₀ hp).mpr
  have h (i : Fin a) := add_le_add (hv i) (hw i)
  have hs := sum_le_sum (s := univ) (fun i _ => h i)
  unfold weightedSum miss at hs
  rw [sum_add_distrib,sum_comm,sum_comm (s := univ),sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul] at hs
  unfold weightedSum mistakes labels
  simp only [mul_add,sum_add_distrib,mul_sum]
  linarith

theorem PastApprox.blocks (A : PastApprox X d) (hx : Tendsto X atTop atTop)
    (e : ℝ) (he : 0 < e) : ∃ r : ℕ, ∀ a : ℕ, 0 < a →
    ∃ (p : ℕ) (f : Signs p → Block a) (g : Signs (a+2*r) → Block a),
      ∀ᶠ n in atTop, pairErrors (X n) ((X n)^2) (labels (d n) a)
        (f ∘ earlier (a+r) p (a+2*r)) (g ∘ history (a+r) (a+2*r)) ≤ a*e := by
  have hd : 0 < e/4 := by positivity
  obtain ⟨r,g,hg⟩ := A _ hd 0
  refine ⟨r,?_⟩
  intro a _
  choose k f hf using fun i : Fin a => A _ hd (r+i.val)
  let p := ∑ i, k i
  have hk (i : Fin a) : k i ≤ p :=
    single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (mem_univ i)
  refine ⟨p,distantPredict k hk f,localPredict g a,?_⟩
  have hl := eventually_all.mpr fun i : Fin a =>
    shift_miss (v := g ∘ earlier 0 r 0) hx hd hg i.val
  have hr := eventually_all.mpr fun i : Fin a =>
    shift_miss (v := f i ∘ earlier 0 (k i) (r+i.val)) hx hd (hf i) i.val
  filter_upwards [hl,hr,hx.eventually (eventually_ge_atTop 2)] with n hn hm hi
  apply block_misses _ _ _ (lt_of_lt_of_le (by norm_num) (harm_lower hi))
  · intro i
    simp only [Function.comp_apply,distant_read]
    exact hm i
  · intro i
    simp only [Function.comp_apply,local_read]
    exact hn i

/-- The subsequence depends only on the signs. The labels and their
one-site predictors may be chosen after passing to that subsequence. -/
theorem remote_subsequence (hx : Tendsto X atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ d : ℕ → ℕ → Label, PastApprox (X ∘ φ) d →
      ∃ A : RemoteApprox, A.X = X ∘ φ ∧ A.Y = (fun n => (X (φ n))^2) ∧ A.d = d := by
  obtain ⟨φ,H,hφ,hn,hp⟩ := extract_profile hx
  refine ⟨φ,hφ,?_⟩
  intro d hd
  have ht := hx.comp hφ.tendsto_atTop
  have he : ∀ᶠ n in atTop, 0 < mass (X (φ n)) ((X (φ n))^2) := by
    filter_upwards [ht.eventually (eventually_ge_atTop 2)] with n hh
    exact lt_of_lt_of_le (by norm_num) (harm_lower hh)
  exact ⟨⟨X ∘ φ,fun n => (X (φ n))^2,d,he,H,hn,hp,hd.blocks ht⟩,rfl,rfl,rfl⟩

theorem past_zero_rate (hx : Tendsto X atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ d : ℕ → ℕ → Label, PastApprox (X ∘ φ) d →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ a : ℕ in atTop, ∀ᶠ n in atTop,
        entropy (X (φ n)) ((X (φ n))^2) (labels (d n) a) ≤ a*ε := by
  obtain ⟨φ,hφ,h⟩ := remote_subsequence hx
  refine ⟨φ,hφ,?_⟩
  intro d hd ε he
  obtain ⟨A,hx',hy',hd'⟩ := h d hd
  simpa only [hx',hy',hd',Function.comp_apply] using A.zero_rate he

end
end Liouville.Residues
