import Liouville.CellReindex
namespace Liouville.Interval
open Fit Residues
noncomputable section
variable {O : OrbitClass} {g : Row} {K c : ℝ} {H T M q : ℕ}

def segments (O : OrbitClass) (K : ℝ) (G : Row) :=
  G = 0 ∨ ∃ lo mid hi : ℕ, lo ≤ mid ∧ ∃ a ∈ O.family, ∃ b ∈ O.family,
    ∃ c : ℝ, |c| ≤ K ∧ ∀ m, G m =
      if lo ≤ m ∧ m < hi then c * (if m < mid then a (m-lo) else b (m-mid)) else 0

def gate (start T : ℕ) (α : ℤ) (M : ℕ) (V : Row) (m : ℕ) :=
  if start < α + (M:ℤ)*m ∧ α + (M:ℤ)*m ≤ start + (T:ℤ)
    then V (α + (M:ℤ)*m).toNat else 0

theorem cross (α : ℤ) (hM : 0 < M) (z : ℤ) :
    ∃ l : ℕ, ∀ m : ℕ, l ≤ m ↔ z < α + (M:ℤ)*m := by
  have h : ∃ m : ℕ, z < α + (M:ℤ)*m := by
    refine ⟨(z-α+1).toNat,?_⟩
    have he := Nat.le_mul_of_pos_left (z-α+1).toNat hM
    have hh : ((z-α+1).toNat:ℤ) ≤ (M:ℤ)*(z-α+1).toNat := by exact_mod_cast he
    omega
  refine ⟨Nat.find h,fun m => ⟨fun hm => ?_,Nat.find_min' h⟩⟩
  exact (Nat.find_spec h).trans_le (add_le_add_left
    (mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hm) (Int.natCast_nonneg M)) _)

theorem step_cut (hg : O.onTiles H g) (hh : 0 < H) (u : ℕ) {D : ℕ} (hd : 0 < D) :
    ∃ k, ∃ a ∈ O.family, ∃ b ∈ O.family, ∀ n, D*n < H →
      g (u+D*n) = if n < k then a n else b (n-k) := by
  obtain ⟨t,v,hv,w,hw,he⟩ := one_cut hg hh le_rfl u
  have hx : ∃ k, t ≤ D*k := ⟨t,Nat.le_mul_of_pos_left _ hd⟩
  let k := Nat.find hx
  have hk : t ≤ D*k := Nat.find_spec hx
  refine ⟨k,_,O.progression v hv 0 D hd,_,O.progression w hw (D*k-t) D hd,fun n hn => ?_⟩
  rw [he _ hn,zero_add]
  by_cases h : n < k
  · rw [if_pos h,if_pos (show D*n < t from lt_of_not_ge fun he' => h.not_ge (Nat.find_min' hx he'))]
  have h' := Nat.mul_le_mul_left D (le_of_not_gt h)
  rw [if_neg h,if_neg (not_lt.mpr (hk.trans h')),Nat.mul_sub]
  congr 1
  omega

theorem gate_segments (hg : O.onTiles H g) (hh : 0 < H) (hc : |c| ≤ K)
    (start : ℕ) (α : ℤ) (hM : 0 < M) (hq : 0 < q) (hd : q ∣ M) (ht : T ≤ q*H) :
    segments O K (gate start T α M (fun t => c * liftDiv q g t)) := by
  obtain ⟨l,hl⟩ := cross α hM start
  obtain ⟨e,he⟩ := cross α hM (start+(T:ℤ))
  have hpos := (hl l).mp le_rfl
  let y := (α + (M:ℤ)*l).toNat
  have hy : (y:ℤ) = α + (M:ℤ)*l := Int.toNat_of_nonneg (by omega)
  have heq (m : ℕ) (hm : l ≤ m) :
      (α + (M:ℤ)*m).toNat = y + M*(m-l) := by
    have h := (hl m).mp hm
    apply Int.ofNat_inj.mp
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ α+(M:ℤ)*m),Int.natCast_add,
      Int.natCast_mul,Int.ofNat_sub hm,hy]
    ring
  have hgate (m : ℕ) : (start < α+(M:ℤ)*m ∧ α+(M:ℤ)*m ≤ start+(T:ℤ)) ↔
      l ≤ m ∧ m < e := by have := he m; have := hl m; omega
  by_cases hv : q ∣ y
  · right
    let D := M/q
    have hD : q*D = M := Nat.mul_div_cancel' hd
    have hp : 0 < D := Nat.pos_of_mul_pos_left (by rw [hD]; exact hM)
    obtain ⟨k,v,hv',w,hw,hcut⟩ := step_cut hg hh (y/q) hp
    refine ⟨l,l+k,e,by omega,v,hv',w,hw,c,hc,fun m => ?_⟩
    unfold gate
    simp only [hgate]
    split
    · next h =>
      have hu := (hl m).mp h.1
      have htop := not_lt.mp (mt (he m).mpr h.2.not_ge)
      have hb : y+M*(m-l) ≤ start+T := by rw [← heq m h.1]; omega
      have hs : D*(m-l) < H := by
        apply lt_of_mul_lt_mul_left _ (Nat.zero_le q)
        rw [← mul_assoc,hD]
        omega
      rw [heq m h.1,liftDiv,if_pos (dvd_add hv (dvd_mul_of_dvd_left hd _))]
      rw [show y+M*(m-l) = y+q*(D*(m-l)) by rw [← mul_assoc,hD],
        Nat.add_mul_div_left _ _ hq,hcut _ hs]
      rw [show m-l-k = m-(l+k) by omega,if_congr (show m-l < k ↔ m < l+k by omega) rfl rfl]
    · rfl
  left
  funext m
  unfold gate
  simp only [hgate]
  split
  · next h =>
    have hn : ¬ q ∣ y+M*(m-l) := fun h' => hv ((Nat.dvd_add_iff_left
      (dvd_mul_of_dvd_left hd (m-l))).mpr h')
    rw [heq m h.1,liftDiv,if_neg hn,mul_zero]
    rfl
  · rfl

end
end Liouville.Interval
