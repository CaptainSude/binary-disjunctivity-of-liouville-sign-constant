import Liouville.SlicePair
namespace Liouville
open Filter Topology Residues
noncomputable section

structure TilePredictor (k : ℕ) (X : ℕ → ℕ) (Q : Marks) where
  a : ℝ
  pos : 0 < a
  small : 8*a < 1
  g : ℕ → ℕ → ℝ
  bound : ∀ n t, |g n t| ≤ 1
  close : ∀ᶠ n in atTop, meanOn (X n)
    (fun t => |readTape (Q n) t - g n t|) ≤ 1/(2*k)
  nets : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, TileNet (blockLen a (X n)) (g n) ε

variable {k : ℕ} {X : ℕ → ℕ} {Q : Marks}
structure SeedLimits (P : TilePredictor k X Q) where
  φ : ℕ → ℕ
  mono : StrictMono φ
  ordinary : ℝ
  L : ℕ → ℝ
  square : ℝ
  sign_mean : Tendsto (fun n => meanOn (X (φ n)) (fun t => sign t * P.g (φ n) t))
    atTop (𝓝 ordinary)
  sign_slice : ∀ j, Tendsto (fun n => conditional P.a j (X (φ n))
    (fun t => sign t * P.g (φ n) t)) atTop (𝓝 (L j))
  mixture : ∀ b, (∀ j, b ≤ L j) → b ≤ ordinary
  second : Tendsto (fun n => meanOn (X (φ n)) (fun t => P.g (φ n) t ^ 2)) atTop (𝓝 square)
  second_slice : ∀ j, Tendsto (fun n => conditional P.a j (X (φ n))
    (fun t => P.g (φ n) t ^ 2)) atTop (𝓝 square)

theorem TilePredictor.limits (P : TilePredictor k X Q) (hm : MertensInput)
    (hx : Tendsto X atTop atTop) : Nonempty (SeedLimits P) := by
  let v : Bool → ℕ → ℕ → ℝ
    | false => P.g
    | true => fun n t => sign t * (P.g n t)^2
  have hv : ∀ i n t, |v i n t| ≤ 1 := by
    rintro (_|_) n t
    · exact P.bound n t
    · simp only [v,abs_mul,sign_abs,one_mul,abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (P.bound n t)
  obtain ⟨φ,L,hφ,_,ho,hs,hl⟩ := extract_signs hm P.pos P.small hx v hv
  have he (n t : ℕ) : sign t * v true n t = P.g n t ^ 2 := by
    have h : sign t ^ 2 = 1 := by rw [← sq_abs,sign_abs,one_pow]
    simp only [v,← mul_assoc,← sq,h,one_mul]
  have hsquare := ho true
  simp_rw [he] at hsquare
  refine ⟨⟨φ,hφ,L false none,fun j => L false (some j),L true none,ho false,?_,
    hl false,hsquare,?_⟩⟩
  · exact fun j => (slice_conditional hm P.pos P.small (hx.comp hφ.tendsto_atTop)).mp
      (hs false j)
  intro j
  have hx' := hx.comp hφ.tendsto_atTop
  have hb : Tendsto (fun n => blockLen P.a (X (φ n))) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((radius_grows P.pos).comp hx')
  have hn : ShortBlocks P.a (X ∘ φ) (P.g ∘ φ) :=
    fun ε hε => splice_eventually hb hε (hφ.tendsto_atTop.eventually (P.nets ε hε))
  have hg : ∀ n t, |(P.g ∘ φ) n t| ≤ 1 := fun n => P.bound (φ n)
  simp only [sq] at hsquare ⊢
  exact hn.pair hn hm P.pos P.small hx' hg hg j hsquare

end
end Liouville
