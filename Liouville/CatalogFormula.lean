import Liouville.CatalogAlgebra
namespace Liouville.Interval.Catalog
open Generated Filter Windows
noncomputable section
variable {D : Catalog} {H : ℕ → ℕ} {v : Rows}

theorem of_tiles {c : ℕ} (h : ∀ᶠ n in atTop, (D.O c).onTiles (H n) (v n)) :
    D.HasScale H v := by
  refine ⟨c,1,one_pos,?_⟩
  filter_upwards [h] with n hn
  simpa only [one_mul] using hn

theorem zero_scale (D : Catalog) (H : ℕ → ℕ) : D.HasScale H 0 :=
  of_tiles (c := 0) (Eventually.of_forall fun _ _ => ⟨_,D.zero 0,fun _ _ => rfl⟩)

theorem HasScale.smul (h : D.HasScale H v) (z : ℝ) : D.HasScale H (z • v) := by
  obtain ⟨i,r,hr,hv⟩ := h
  rcases lt_trichotomy z 0 with hz | rfl | hz
  · refine ⟨i,(-z)*r,by have := neg_pos.mpr hz; positivity,?_⟩
    filter_upwards [hv] with n hn
    intro q
    obtain ⟨f,hf,he⟩ := hn q
    refine ⟨_,D.neg _ _ hf,fun t ht => ?_⟩
    simp only [Pi.smul_apply,smul_eq_mul,he t ht,Pi.neg_apply]
    ring
  · rw [zero_smul]
    exact zero_scale D H
  refine ⟨i,z*r,by positivity,?_⟩
  filter_upwards [hv] with n hn
  intro q
  obtain ⟨f,hf,he⟩ := hn q
  exact ⟨f,hf,fun t ht => by simp only [Pi.smul_apply,smul_eq_mul,he t ht,mul_assoc]⟩

theorem HasScale.clip (h : D.HasScale H v) :
    ∃ c, ∀ᶠ n in atTop, (D.O c).onTiles (H n) (clipRow v n) := by
  obtain ⟨i,r,_,hv⟩ := h
  obtain ⟨c,hc⟩ := D.clipped i r
  refine ⟨c,?_⟩
  filter_upwards [hv] with n hn
  intro q
  obtain ⟨f,hf,he⟩ := hn q
  exact ⟨_,hc f hf,fun t ht => by rw [clipRow,he t ht]⟩

theorem formula (hp : D.Products) (g : ℕ → Rows) (hg : ∀ i, D.HasScale H (g i))
    (u : Formula ℚ) : D.HasScale H (rational g u) := by
  unfold rational
  induction u with
  | atom i => exact hg i
  | add _ _ ha hb => exact ha.add hb
  | mul _ _ ha hb => exact HasScale.mul hp ha hb
  | scale r _ h => exact h.smul r
  | cut _ h =>
    obtain ⟨c,hc⟩ := h.clip
    exact of_tiles hc

theorem refine_tiles {O : OrbitClass} {f : ℕ → ℝ} {t T : ℕ} (hT : 0 < T)
    (hd : t ∣ T) (h : O.onTiles T f) : O.onTiles t f := by
  obtain ⟨k,rfl⟩ := hd
  have hk : 0 < k := Nat.pos_of_mul_pos_left hT
  intro q
  obtain ⟨w,hw,he⟩ := h (q/k)
  refine ⟨_,O.progression _ hw (q%k*t) 1 one_pos,fun i hi => ?_⟩
  have hl : q%k*t+i < t*k := by
    rw [Nat.mul_comm t]
    have hh := Nat.mul_le_mul_right t (Nat.mod_lt q hk)
    rw [Nat.succ_mul] at hh
    omega
  rw [one_mul,← he _ hl,← Nat.add_assoc]
  congr 2
  rw [Nat.mul_comm t k,← Nat.mul_assoc,← Nat.add_mul,Nat.div_add_mod']

end
end Liouville.Interval.Catalog
