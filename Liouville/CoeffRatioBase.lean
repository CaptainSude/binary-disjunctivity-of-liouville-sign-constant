import Liouville.LocalTower
namespace Liouville.Coeff
noncomputable section
open scoped Classical
variable {α G : Type} [CommGroup G] {j e : ℕ}

/-- All representatives of the coset of jth powers containing b. -/
def representatives (j : ℕ) (b : G) := {t : G | ∃ g : G, b = t*g^j}

private theorem transport {b c p q : G} (h : q^j*b = p^j*c) :
    representatives j b ⊆ representatives j c := by
  rintro t ⟨g,rfl⟩
  refine ⟨q*g/p,?_⟩
  apply mul_left_cancel (a:=p^j)
  rw [← h,div_pow,mul_pow q g]
  calc
    q^j*(t*g^j) = t*(q^j*g^j) := by ac_rfl
    _ = t*(p^j*(q^j*g^j/p^j)) := by rw [mul_div_cancel]
    _ = _ := by ac_rfl

/-- A single choice of representatives and roots, made before any edge
labels are specified. -/
theorem split_powers (j : ℕ) (b : α → G) :
    ∃ key a : α → G, (∀ x, b x = key x*(a x)^j) ∧
      ∀ x y : α, ∀ p q : G, q^j*b x = p^j*b y → key x = key y := by
  let pick (S : Set G) := if h : S.Nonempty then h.choose else 1
  let key (x : α) := pick (representatives j (b x))
  have hh (x : α) : ∃ g, b x = key x*g^j := by
    have hn : (representatives j (b x)).Nonempty := ⟨b x,1,by simp⟩
    unfold key pick
    rw [dif_pos hn]
    exact hn.choose_spec
  choose a ha using hh
  refine ⟨key,a,ha,?_⟩
  intro x y p q h
  exact congrArg pick (Set.Subset.antisymm (transport h) (transport h.symm))

theorem ratio (j : ℕ) (b : α → G) :
    ∃ a : α → G, ∀ x y : α, ∀ p q : G, q^j*b x = p^j*b y →
      ∃ z : G, z^j = 1 ∧ q*a x = p*(z*a y) := by
  obtain ⟨key,a,ha,hk⟩ := split_powers j b
  refine ⟨a,?_⟩
  intro x y p q h
  have he := hk x y p q h
  rw [ha x,ha y,he,mul_left_comm,mul_left_comm (p^j)] at h
  refine ⟨(q*a x)/(p*a y),?_,?_⟩
  · rw [div_pow,mul_pow,mul_pow,mul_left_cancel h,div_self']
  rw [mul_left_comm p,div_mul_cancel]
end
end Liouville.Coeff
