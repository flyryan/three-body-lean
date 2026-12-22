import SevenReduction

/-! Seven independent measurements force the full set of polynomial identities. -/
namespace Three.Seven
noncomputable section
open Symmetry RealPhase RealPhase.Data _root_.Three.SixField
variable {m : Data} {h η : ℝ} {ℓ : V ℝ} {δ : ℝ → ℝ} {D : Phase → Phase}
  {P J : Ideal Phase} {S : Set Snapshot}
  {Q : Ideal Phase} {n : ℕ} {r : Snapshot}
  {ι : Type} {v : ι → Phase} {y : ι → ℝ}


variable [Fintype ι]

theorem avoid (a : Radial.Ordinary v) (w : measured m h ℓ v)
    (b : 7≤Fintype.card ι)
    (k : AlgebraicIndependent (base m h ℓ) (observe (relative r) ∘ v)) :
    ¬∃ S∈Thin.catalogue m h ℓ, r∈S := by
  rintro ⟨_,⟨P,⟨q,f,_⟩,rfl⟩,e⟩
  exact Radial.seven q.prime q.size a b (free f w e.2 (read_scalar e.1) k)

theorem full (a : Radial.Ordinary v) (w : measured m h ℓ v)
    (b : 7≤Fintype.card ι) (j : r∈m.shell h ℓ) (u : ℓ≠0)
    (k : AlgebraicIndependent (base m h ℓ) (observe (relative r) ∘ v)) :
    Trace.hull m r=m.shell h ℓ := by
  by_contra t
  exact avoid a w b k ((Thin.characterize u j).mp t)

variable {I : Set ℝ} {p z : ℝ → Triple} {s : ℝ}

theorem arc (a : Radial.Ordinary v) (w : measured m h ℓ v)
    (b : 7≤Fintype.card ι) (c : m.CartesianMotion I p z) (j : s∈I)
    (q : (p s,z s)∈m.shell h ℓ) (u : ℓ≠0)
    (k : AlgebraicIndependent (base m h ℓ) (observe (relative (p s,z s)) ∘ v)) :
    cartEquations (Trace.arc I p z) = cartEquations (m.shell h ℓ) := by
  rw [(Trace.same_equations c j).1,full a w b q u k]

end
end Three.Seven
