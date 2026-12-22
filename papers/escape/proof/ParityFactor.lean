import ParityGroup

/-! The rational product of a distance and the matching part of a coefficient. -/
namespace Three.Parity
noncomputable section
open ZPlane ZPlane.Body Charted Divisor SquareClasses
variable {K : Type*} [Field K] {x y z : K} {i j l : Fin 3} {σ : Fin 3 → K →+* K}
    {D : K → K} {T : Subring K} {P : Body K}


def component (P : Body K) (σ : Fin 3 → K →+* K) (i : Fin 3) (x : K) :=
  P.ρ i*part σ i x

variable {k : Type*} [Field k] [CharZero K] {ι : k →+* K}
    (M : P.Model ι.range) (s : Branch.Roots M.cart P.ρ σ)
include M s

lemma symmetries : Commuting σ :=
  commute s (M.generated M.inside) M.inside.field M.indep

lemma invariant (i : Fin 3) (x : K) : fixed σ (component P σ i x) :=
  product (Parity.root s i) (character (symmetries M s) i x)

lemma belongs (i : Fin 3) (x : K) : component P σ i x∈M.cart :=
  rational s (M.generated M.inside) M.inside.field M.indep (invariant M s i x)

lemma support (x : K) (h : x∈M.cart) : fixed σ x :=
  fun j => s.fix j x h

lemma descended (h : fixed σ x) : x∈M.cart :=
  rational s (M.generated M.inside) M.inside.field M.indep h

lemma in_cover {T : Subring K} (l : Branch.Roots T P.ρ σ)
    (k : y∈M.cart) (v : y*x∈cover T P.ρ) (i) : y*part σ i x∈cover T P.ρ := by
  rw [←times _ _ (support M s y k)]
  exact kept (fun j _ b => Branch.signed_subset l j b) v i

end
end Three.Parity
