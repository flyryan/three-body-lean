import IsoCartesianPhysical

/-! The equal pair may initially be allowed to depend on the observation. -/
namespace Three.IsoCartesian
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace RealPhase.Fibre Axial IsoSample
variable {E : Type} [Field E] {φ : Phase →+* E} {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot}
  {t : Edge} {F : E → E} {r : Snapshot}


def detected (S : Set Snapshot) := ∀ r∈S,∃ t,equalAt t r

def gapVar (t : Edge) := rootVar (Axial.left t)-rootVar (Axial.right t)

lemma gap_read (v : m.Valid r) (t) :
    observe (relative r) (gapVar t)=0 ↔ equalAt t r := by
  rw [gapVar,map_sub,Jacobi.root_value v,Jacobi.root_value v,sub_eq_zero]
  rfl

lemma contains (z : ∀ r∈S,m.Valid r) (a : detected S) :
    (gapVar .x*gapVar .y)*gapVar .z∈equationsOf S := by
  rintro _ ⟨r,i,rfl⟩
  obtain ⟨t,e⟩:=a r i
  have u:=(gap_read (z r i) _).mpr e
  rw [map_mul,map_mul]
  cases t <;> simp only [u,zero_mul,mul_zero]

theorem choose (z : ∀ r∈S,m.Valid r) (p : (equationsOf S).IsPrime)
    (a : detected S) : ∃ t,pairs t S := by
  suffices b : ∃ t,gapVar t∈equationsOf S by
    obtain ⟨t,k⟩:=b
    exact ⟨t,fun r i=>(gap_read (z r i) t).mp (k _ (Set.mem_image_of_mem relative i))⟩
  rcases p.mem_or_mem (contains z a) with e|e
  · rcases p.mem_or_mem e with w|w
    · exact ⟨.x,w⟩
    exact ⟨.y,w⟩
  exact ⟨.z,e⟩

theorem classify (z : ∀ r∈S,m.Valid r) (p : (equationsOf S).IsPrime)
    (u : m.Invariant (equationsOf S)) (a : detected S) :
    IsoSample.Equal S ∨ ∃ t, pairs t S ∧ mirror m t S := by
  obtain ⟨t,f⟩:=choose z p a
  exact (necessary z p u f).imp_right fun b=>⟨t,f,b⟩

end
end Three.IsoCartesian
