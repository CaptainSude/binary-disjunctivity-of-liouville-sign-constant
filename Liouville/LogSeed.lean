import Liouville.BandPeriod
namespace Liouville
open Filter Topology Residues
noncomputable section

def blockLen (a : ℝ) (x : ℕ) := ⌊radius a x⌋₊

theorem block_sublinear (hm : MertensInput) {a : ℝ} (ha : 0 < a) (hu : 8*a < 1) :
    Tendsto (fun x : ℕ => (blockLen a x:ℝ)/((x:ℝ)+1)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (band_period hu)
    (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [(radius_grows ha).eventually (logBand_size hm 0)] with x hx
  rw [← mul_div_right_comm,one_mul]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hh : 2*blockLen a x ≤ bandProduct (radius a x) := hx.product
  exact_mod_cast (show blockLen a x ≤ bandProduct (radius a x) by omega)

def NetAt (B : ℕ) (g : ℕ → ℝ) (ε : ℝ) : Prop :=
  ∃ N : ℕ, ∃ net : Fin N → Fin B → ℝ, (∀ r i, |net r i| ≤ 1) ∧
    (∀ t : ℕ, ∃ r, ∀ i : Fin B, |net r i - g (t+i.val)| ≤ ε) ∧
    Real.log N / B ≤ ε/2

def sliceValue (a : ℝ) (j x : ℕ) (g : ℕ → ℝ) :=
  let p := bandPrimes (radius a x)
  meanOn x (fun t => sign t * g t * indicator p j t) / rowMean p j 0

theorem tests_of_slice {a : ℝ} {j x : ℕ} {g : ℕ → ℝ} {c ε : ℝ}
    (hp : 0 < mass x (x^2)) (he : 0 < ε)
    (hb : BandSize (bandPrimes (radius a x)) (blockLen a x) j)
    (ht : 1/((x:ℝ)+1) * (bandProduct (radius a x):ℝ) ≤ mass x (x^2)*ε)
    (hn : NetAt (blockLen a x) g ε) (hs : sliceValue a j x g ≤ c + ε) :
    Nonempty (SeedTests (blockLen a x) x j g c ε) := by
  obtain ⟨N,net,hnet,hclose,hcost⟩ := hn
  choose ind hi using hclose
  let p := bandPrimes (radius a x)
  refine ⟨⟨logBand (radius a x),p,hb,?_,ht,Fin N,ind,net,hnet,hi,?_,?_⟩⟩
  · intro u v h
    exact (Nat.coprime_primes (logBand_mem.mp u.property).1 (logBand_mem.mp v.property).1).mpr
      (fun e => h (Subtype.ext e))
  · simpa using hcost
  · have hq : 0 < rowMean p j 0 := (floorMass_pos j).trans_le hb.lower
    have h := (div_le_iff₀ hq).mp hs
    have hu : rowMean p j 0 ≤ 1 := by
      letI : Nonempty (Rows p) := ⟨fun i => ⟨0,hb.pos i⟩⟩
      have hN : 0 < (Fintype.card (Rows p):ℝ) := by exact_mod_cast Fintype.card_pos
      apply (div_le_iff₀ hN).mpr
      have ht := Finset.sum_le_sum (s := Finset.univ) (fun z : Rows p => fun _ =>
        (show event j (fun i => (z i).val = 0) ≤ 1 by unfold event Residues.flag; split <;> norm_num))
      simpa using ht
    rw [mul_comm (mass _ _)]
    exact (div_le_iff₀ hp).mp (h.trans (by linarith [mul_le_mul_of_nonneg_right hu he.le]))

theorem LowRate.slice_floor {k j : ℕ} {m a : ℝ} {X : ℕ → ℕ} {D Q : Marks}
    {g : ℕ → ℕ → ℝ} (h : LowRate X D) (hm : MertensInput) (ha : 0 < a) (hu : 8*a < 1)
    (hk : 0 < k) (hv : ExactMarks D) (hx : Tendsto X atTop atTop)
    (hc : Tendsto (fun n => cover (X n) (D n)) atTop (𝓝 m))
    (hg : ∀ n t, |g n t| ≤ 1)
    (hq : ∀ᶠ n in atTop, k*diff (X n) (Q n) (D n) ≤ 1/4)
    (hap : ∀ᶠ n in atTop, meanOn (X n) (fun t => |readTape (Q n) t - g n t|) ≤ 1/(2*k))
    (hn : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, NetAt (blockLen a (X n)) (g n) ε)
    {c : ℝ} (hlt : c < m - 1/k) :
    ∀ᶠ n in atTop, c < sliceValue a j (X n) (g n) := by
  by_contra hbad
  have bad : ∃ᶠ n in atTop, sliceValue a j (X n) (g n) ≤ c := by
    change ¬∀ᶠ n in atTop, ¬sliceValue a j (X n) (g n) ≤ c
    simpa only [not_le] using hbad
  have hb : Tendsto (fun n => blockLen a (X n)) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((radius_grows ha).comp hx)
  apply hlt.not_ge
  apply SeedWindow.recover (j := j)
  apply h.seed_forecast hk hv hx hb ((block_sublinear hm ha hu).comp hx) hc hg hq hap
  intro ε he
  have ht := hx.eventually ((tendsto_order.mp (band_period hu)).2 (ε/2) (by positivity))
  apply (bad.and_eventually ((hn ε he).and ((hx.eventually (eventually_ge_atTop 2)).and
    (ht.and (((radius_grows ha).comp hx).eventually (logBand_size hm j)))))).mono
  rintro n ⟨hs,hnet,hX,hp,hband⟩
  have hmass := harm_lower hX
  exact tests_of_slice (by linarith) he hband
    (hp.le.trans (by linarith [mul_le_mul_of_nonneg_right hmass he.le])) hnet (hs.trans (le_add_of_nonneg_right he.le))

end
end Liouville
