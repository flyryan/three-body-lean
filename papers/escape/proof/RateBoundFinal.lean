import RateBoundCollect

/-! One uniform bound for every finite velocity fiber, even on exceptional placements. -/
namespace Three.RateBound
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction MvPolynomial Set Filter Topology RateModel RateInput
variable {q v : Triple} {m : Data} {h : ℝ} {S : Set Snapshot} {ℓ : V ℝ}


theorem bound (u : ∀ r∈S,m.Valid r) (a : m.algebraicOnEnergy h S) :
    ∃ N : ℕ, ∀ q,(fibre S q).Finite →
      ∃ U : Finset Triple,U.card≤N ∧ (U : Set Triple)=fibre S q := by
  obtain ⟨f,l⟩:=present u a
  choose N k using fun i=>BoundaryBound.uniform f (rate i)
  refine ⟨∏ i,N i,fun q g=>?_⟩
  by_cases r : m.Centered q
  · apply collect N q (m:=m) (fun x t=>(u x t).2.2)
    intro i
    have w:=k i (eval q.pair)
    rw [l q r i] at w
    exact w (g.image _)
  refine ⟨∅,by simp,?_⟩
  ext x
  have z : x∉fibre S q:=fun b=>r (u (q,x) b).2.1
  simp [z]

theorem generic (u : ∀ r∈S,m.Valid r) (a : m.algebraicOnEnergy h S) :
    finiteRates S ↔ ∃ (N : ℕ) (p : R),p∉positionEquations S ∧
      ∀ q : Triple,eval q.pair p≠0 →
        ∃ U : Finset Triple,U.card≤N ∧ (U : Set Triple)=fibre S q := by
  constructor
  · rintro ⟨p,j,v⟩
    obtain ⟨N,k⟩:=bound u a
    exact ⟨N,p,j,fun q r=>k q (v q r)⟩
  rintro ⟨_,p,j,v⟩
  refine ⟨p,j,fun q r=>?_⟩
  obtain ⟨U,_,k⟩:=v q r
  change (fibre S q).Finite
  rw [←k]
  exact U.finite_toSet

end
end Three.RateBound
