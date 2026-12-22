import RateModelSystem

/-! The model has exactly the physical readings over centered placements. -/
namespace Three.RateModel
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction MvPolynomial Set Filter Topology RateInput BoundaryFocus
variable {q v : Triple} {m : Data} {h : ℝ} {S : Set Snapshot} {ℓ : V ℝ} {N : ℕ}


def fibre (S : Set Snapshot) (q : Triple) : Set Triple := {v | (q,v)∈S}

def readings (S : Set Snapshot) (q : Triple) (i : Idx) : Set ℝ :=
  (fun v : Triple=>v.pair i) '' fibre S q

theorem present (u : ∀ r∈S,m.Valid r) (a : m.algebraicOnEnergy h S) :
    ∃ f : Test, ∀ q,m.Centered q → ∀ i,
      values (eval q.pair) f (rate i)=readings S q i := by
  obtain ⟨n,p,g⟩:=a
  refine ⟨target m h p,fun q c i=>?_⟩
  ext t
  constructor
  · rintro ⟨x,j,rfl⟩
    obtain ⟨d,k⟩:=(roots q x m h p).mp j
    have r : m.Valid (q,m.body (lift x)):=⟨apart d,c,m.body_centered _⟩
    refine ⟨m.body (lift x),(g _ r).mpr k,?_⟩
    change (m.body (lift x)).pair i=read q x (rate i)
    rw [m.body_pair,rate_read]
  rintro ⟨v,k,rfl⟩
  have b:=u (q,v) k
  obtain ⟨d,y⟩:=extension b.1 v
  refine ⟨extend q v,(roots q _ m h p).mpr ⟨d,?_⟩,?_⟩
  · rw [y,m.centered_body b.2.2]
    exact (g (q,v) b).mp k
  change read q (extend q v) (rate i)=v.pair i
  rw [rate_read,y]

end
end Three.RateModel
