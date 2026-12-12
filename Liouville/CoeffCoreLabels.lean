import Liouville.CoeffCore
namespace Liouville.Coeff
open Finset Tower Replicate
noncomputable section
open scoped Classical
variable {V I G : Type} {D : Network V I G} {A : Part D}

abbrev Label (V : Type) := V × ℕ × ℕ

def admissible (D : Network V I G) (A : Part D) (z : Label V) :=
  A.links.filter fun i => D.src i = z.1 ∧ (D.p i).Coprime (z.2.1*z.2.2) ∧
    (D.q i).Coprime (z.2.1*z.2.2)

def advance (D : Network V I G) (z : Label V) (i : I) : Label V :=
  (D.dst i,z.2.1*D.p i,z.2.2*D.q i)

def next (A : Part D) (W : Finset (Label V)) :=
  W.biUnion (fun z => (admissible D A z).image (advance D z))

end
end Liouville.Coeff
