import ExitGermField

/-! The graph of eventual differentiation is single valued in the field. -/
namespace Three.ExitGerm
noncomputable section
open Filter Topology Set ExitLift 
variable {f g h p q : ℝ → ℝ} {s t : ℝ}


def graph (x y : E) := ∃ f g : ℝ→ℝ, along f g ∧ put f=x ∧ put g=y

lemma constant (x : ℝ) : graph (k x) 0 :=
  ⟨fun _=>x,0,Eventually.of_forall fun t=>hasDerivAt_const t x,rfl,rfl⟩

lemma tick : graph time 1 :=
  ⟨id,1,Eventually.of_forall fun t=>hasDerivAt_id t,rfl,rfl⟩

def jet : Jet E where
  atPair := graph
  one := by simpa only [map_one] using constant 1
  add := by
    rintro _ _ _ _ ⟨a,b,u,rfl,rfl⟩ ⟨c,d,v,rfl,rfl⟩
    exact ⟨a+c,b+d,(u.and v).mono fun _ e=>e.1.add e.2,rfl,rfl⟩
  neg := by
    rintro _ _ ⟨a,b,u,rfl,rfl⟩
    exact ⟨-a,-b,u.mono fun _ e=>e.neg,rfl,rfl⟩
  mul := by
    rintro _ _ _ _ ⟨a,b,u,rfl,rfl⟩ ⟨c,d,v,rfl,rfl⟩
    exact ⟨a*c,b*c+a*d,(u.and v).mono fun _ e=>e.1.mul e.2,rfl,rfl⟩
  atZero := by
    rintro _ ⟨a,b,u,e,rfl⟩
    have z : ∀ᶠ s in F,a s=0:=eq.mp (show put a=put 0 from e)
    exact eq.mpr (show ∀ᶠ s in F,b s=0 from z.mp (avoids u))

end
end Three.ExitGerm
