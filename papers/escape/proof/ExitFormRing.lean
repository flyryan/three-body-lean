import ExitClockFinal

/-! Linear and multiplicative operations on functions represented by the phase ring. -/
namespace Three.ExitForm
noncomputable section
open RealPhase ExitWave ExitPlane ExitLine ExitKernel ExitAngle ExitImpulse ExitSensor 
variable {v b q : Point} {m : Data} {d s t δ g : ℝ} {f k : Point → Point → ℝ}


def Rep (d : ℝ) (v : Point) (f : Point → Point → ℝ) :=
  ∃ p : Phase, ∀ Q P : Point, ExitImpulse.regular v Q →
    RealPhase.observe (d • Q,P) p=f Q P

lemma const_eval {z : State} (a : Apart z.1) (x : ℝ) :
    RealPhase.observe z (sc x)=x := by
  change sample z.1 z.2 (MvPolynomial.C (RealPhase.line x))=x
  rw [sample_eq a,at_C,value_line]

lemma const (e : 0<d) (v : Point) (a : ℝ) : Rep d v (fun _ _=>a) :=
  ⟨sc a,fun x y p=>const_eval (z:=(d • x,y)) (PathForce.apart_smul e.ne' p.apart) a⟩

lemma Rep.add (a : Rep d v f) (b : Rep d v k) : Rep d v (fun x y=>f x y+k x y) := by
  obtain ⟨p,j⟩:=a
  obtain ⟨q,l⟩:=b
  exact ⟨p+q,fun x y r=>by rw [map_add,j _ _ r,l _ _ r]⟩

lemma Rep.sub (a : Rep d v f) (b : Rep d v k) : Rep d v (fun x y=>f x y-k x y) := by
  obtain ⟨p,j⟩:=a
  obtain ⟨q,l⟩:=b
  exact ⟨p-q,fun x y r=>by rw [map_sub,j _ _ r,l _ _ r]⟩

lemma Rep.mul (a : Rep d v f) (b : Rep d v k) : Rep d v (fun x y=>f x y*k x y) := by
  obtain ⟨p,j⟩:=a
  obtain ⟨q,l⟩:=b
  exact ⟨p*q,fun x y r=>by rw [map_mul,j _ _ r,l _ _ r]⟩

lemma Rep.congr (a : Rep d v f) (j : ∀ x y,ExitImpulse.regular v x → f x y=k x y) :
    Rep d v k := by
  obtain ⟨p,r⟩:=a
  exact ⟨p,fun x y i=>(r x y i).trans (j x y i)⟩

end
end Three.ExitForm
