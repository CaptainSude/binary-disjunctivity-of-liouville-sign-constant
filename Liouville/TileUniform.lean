import Liouville.TileProfile
import Liouville.TileVariation

namespace Liouville.Tile
noncomputable section
variable {b m n : ℕ} {J : Fin b → Fin b → ℤ} {K K' : ℝ}
    {a d : Vec b} {z : ℝ} {l : Key b} {v : Key (b+1)} {X Y : Jet b}

theorem Good.mono (h : Good J K a d z l v) (hle : K ≤ K') :
    Good J K' a d z l v :=
  ⟨fun j => (h.1 j).trans hle,fun j => (h.2.1 j).trans hle,h.2.2.trans hle⟩

theorem Related.mono (h : Related J m K X Y) (hle : K ≤ K') :
    Related J m K' X Y := by
  obtain ⟨a,d,g,z,ha,hd,hg,hz,he⟩ := h
  exact ⟨a,d,g,z,fun j => (ha j).trans hle,fun j => (hd j).trans hle,hg,hz.trans hle,he⟩

theorem Uniform.mono {F : ℝ → Jet b} (h : Uniform J K n F) (hle : K ≤ K') :
    Uniform J K' n F :=
  fun i hi t ht => (h i hi t ht).mono hle

theorem uniform (J : Fin b → Fin b → ℤ) :
    ∃ K : ℝ, 1 ≤ K ∧ (∀ i j, |(J i j:ℝ)| ≤ K) ∧
      ∀ {n : ℕ} {F : ℝ → Jet b} {H : ℝ}, 0 < n → 1 ≤ H → Regular H F →
      (2:ℝ)/5/n ≤ 1/H^2 → Uniform J K n F := by
  obtain ⟨K,hK,hJ,hv⟩ := variation J
  refine ⟨K,hK,hJ,?_⟩
  intro n F H hn hH hf hw i hi t ht
  have hp : 0 < H := by linarith
  obtain ⟨h₁,h₂⟩ := grid_bounds hn hi
  have hl : |(grid n).left i| ≤ 1/5 :=
    abs_le.mpr ⟨by linarith only [h₁],ht.1.trans (ht.2.trans h₂)⟩
  have hs : |t| ≤ 1/5 :=
    abs_le.mpr ⟨by linarith only [h₁,ht.1],ht.2.trans h₂⟩
  have hu : |t - (grid n).left i| ≤ 1/H^2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
    exact (sub_le_sub ht.2 (le_refl ((grid n).left i))).trans ((grid_width hn i).le.trans hw)
  have ht' : H*|t - (grid n).left i| ≤ 1/H :=
    (mul_le_mul_of_nonneg_left hu hp.le).trans_eq (by field_simp)
  obtain ⟨ha,hd,_⟩ := hf _ _ hl hl
  obtain ⟨_,_,h₃,h₄,h₅⟩ := hf _ _ hs hl
  exact hv H hH (F ((grid n).left i)) (F t) ha hd
    (fun j => (h₃ j).trans ht') (fun j => (h₄ j).trans ht') (h₅.trans ht')

end
end Liouville.Tile
