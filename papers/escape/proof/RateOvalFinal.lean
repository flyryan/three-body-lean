import RateOvalClosed

/-! Every individual velocity reading has closed compact range at a represented placement. -/
namespace Three.RateOval
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction MvPolynomial Set Filter Topology RateModel RateInput
variable {q v : Triple} {m : Data} {h : ℝ} {S : Set Snapshot} {ℓ : V ℝ}


theorem compact (k : q.apart) (d : m.Centered q) (a : m.algebraicOnEnergy h S) :
    IsCompact (sectionAt m S q) := by
  let b := edgeCap m (2*m.mass*(h+m.potential q))
  have t : IsCompact (Icc (-b) b) := isCompact_Icc
  apply t.of_isClosed_subset (closed k d a)
  obtain ⟨N,p,j⟩:=a
  intro w u
  exact box m w q (((j (q,m.body w) ⟨k,d,m.body_centered w⟩).mp u).1)

theorem readings_compact (u : ∀ r∈S,m.Valid r) (a : m.algebraicOnEnergy h S)
    (k : q.apart) (d : m.Centered q) (i : Idx) : IsCompact (readings S q i) := by
  have eq : readings S q i = (fun w : Point => w i) '' sectionAt m S q := by
    ext t
    constructor
    · rintro ⟨v,b,rfl⟩
      refine ⟨v.pair,?_,rfl⟩
      change (q,m.body v.pair)∈S
      rw [m.centered_body (u (q,v) b).2.2]
      exact b
    rintro ⟨w,c,rfl⟩
    exact ⟨m.body w,c,congrFun (m.body_pair w) i⟩
  rw [eq]
  exact (compact k d a).image (continuous_apply i)

end
end Three.RateOval
