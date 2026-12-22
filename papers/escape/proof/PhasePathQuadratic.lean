import PhasePathVanishing

/-! Reduction modulo the kinetic energy constraint along an interpolating line. -/
namespace Three.PhasePath
noncomputable section
open Filter Topology Polynomial
variable {f g w : ℝ → ℝ} {F G : ℝ → ℝ → ℝ} {s v : ℝ}

def LinearAfter (w : ℝ→ℝ) (F : ℝ→ℝ→ℝ) :=
  ∃ a b : ℝ→ℝ, Regular a ∧ Regular b ∧ ∀ s v, v^2=w s → F s v=a s+b s*v

lemma Regular.lift (f : Regular g) : LinearAfter w (fun s _=>g s) :=
  ⟨g,fun _=>0,f,Regular.const 0,fun _ _ _=>by simp⟩

lemma LinearAfter.var : LinearAfter w (fun _ v=>v) :=
  ⟨fun _=>0,fun _=>1,Regular.const 0,Regular.const 1,fun _ _ _=>by simp⟩

lemma LinearAfter.add (f : LinearAfter w F) (g : LinearAfter w G) :
    LinearAfter w (fun s v=>F s v+G s v) := by
  obtain ⟨a,b,d,e,k⟩:=f
  obtain ⟨c,u,p,q,l⟩:=g
  refine ⟨_,_,d.add p,e.add q,?_⟩
  intro t x h
  dsimp only
  rw [k t x h,l t x h]
  ring

lemma LinearAfter.mul (f : LinearAfter w F) (g : LinearAfter w G) (z : Regular w) :
    LinearAfter w (fun s v=>F s v*G s v) := by
  obtain ⟨a,b,d,e,k⟩:=f
  obtain ⟨c,u,p,q,l⟩:=g
  refine ⟨_,_,(d.mul p).add ((e.mul q).mul z),(d.mul q).add (e.mul p),?_⟩
  intro t x h
  dsimp only
  rw [k t x h,l t x h,←h]
  ring

lemma LinearAfter.sub (f : LinearAfter w F) (g : LinearAfter w G) :
    LinearAfter w (fun s v=>F s v-G s v) := by
  obtain ⟨a,b,d,e,k⟩:=f
  obtain ⟨c,u,p,q,l⟩:=g
  refine ⟨_,_,d.sub p,e.sub q,?_⟩
  intro t x h
  dsimp only
  rw [k t x h,l t x h]
  ring

end
end Three.PhasePath
