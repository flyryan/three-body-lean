import FlightPairFinal

/-! The cycle 1, 2, 3 to 2, 3, 1 on centered mechanics. -/
namespace Three.CycleMass
noncomputable section
open RealPhase Filter Topology Set RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap PlanarRates ExitPlane ExitSpatial OpenBarrier OpenEntry OpenLaw RateRigid 
variable {m : Data} {q u v : Triple} {E s t : ℝ} {ℓ n : V ℝ} {S : Set Snapshot} {I : Set ℝ} {p w : ℝ → Triple} {b : Point} {r : Snapshot} 


def data (m : Data) : Data := ⟨m.m₂,m.m₃,m.m₁,m.G,m.h₂,m.h₃,m.h₁,m.hG⟩

def body (p : Triple) : Triple := ⟨p.b,p.c,p.a⟩

def state (r : Snapshot) : Snapshot := (body r.1,body r.2)

lemma apart (h : q.apart) : (body q).apart :=
  ⟨h.2.1,h.2.2.symm,h.1.symm⟩

lemma centered (h : m.Centered q) : (data m).Centered (body q) := by
  change m.m₂ • q.b + m.m₃ • q.c + m.m₁ • q.a = 0
  rw [add_comm,←add_assoc]
  exact h

lemma reverse (a b : V ℝ) : len (a-b)=len (b-a) := by
  unfold len
  congr 1
  simp [dot3]
  ring

lemma energy (m : Data) (p v : Triple) :
    (data m).energy (body p) (body v)=m.energy p v := by
  simp only [RealPhase.Data.energy,kinetic,potential,data,body]
  rw [reverse p.a p.b,reverse p.a p.c]
  ring

lemma angular (m : Data) (p v : Triple) :
    (data m).angular (body p) (body v)=m.angular p v := by
  simp only [RealPhase.Data.angular,data,body]
  abel

lemma valid (h : m.Valid r) : (data m).Valid (state r) :=
  ⟨⟨h.1.2.1,h.1.2.2.symm,h.1.1.symm⟩,centered h.2.1,centered h.2.2⟩

lemma level (h : r∈m.shell E ℓ) : state r∈(data m).shell E ℓ :=
  ⟨valid h.1,(energy m r.1 r.2).trans h.2.1,(angular m r.1 r.2).trans h.2.2⟩

end
end Three.CycleMass
