import TurnCriticalFinal

/-! Retain only the part with weight minus one under scaling. -/
namespace Three.TurnProject
noncomputable section
open TurnCritical IsoGlobal LinePole LogPole LineField Locus Polynomial LineValue ZPlane
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E] {φ : K[X] →+* E}
  {δ : K → K} {D Z : E → E} {A H F U L g u x y : E} {S : Subring E}
  {N : ℕ} {c : ℕ → E} {a b : K} {p : Point K E}


def project (Z : E → E) (x : E) := -(Z (Z x)+2*Z x)

omit [CharZero E] in
theorem commute (d : Law D) (w : ∀ x,D (Z x)=Z (D x)) (x : E) :
    D (project Z x)=project Z (D x) := by
  have j:D 2=0:=by simpa using LineField.number d 2
  rw [project,project,d.neg,d.add,prodD d,j,w,w,zero_mul,zero_add]

omit [CharZero E] in
theorem product (z : Law Z) (v : Z g=0) : project Z (H*g)=project Z H*g := by
  unfold project
  rw [prodD z H,v,mul_zero,add_zero,prodD z,v]
  ring

omit [CharZero E] in
theorem projected (d : Law D) (z : Law Z) (w : ∀ x,D (Z x)=Z (D x))
    (f : project Z H=F) (l : D L=H*g) (r : Z g=0) :
    D (project Z L)=F*g := by
  rw [commute d w,l,product z r,f]

omit [CharZero E] in
theorem potential {h W : E} (z : Law Z) (e : Z h=0) (f : Z F= -F) (k : Z W= -2*W) :
    project Z (h+F+W)=F := by
  have j:Z 2=0:=by simpa using LineField.number z 2
  unfold project
  simp only [z.add,z.neg,prodD z,e,f,k,j,z.zero]
  ring

end
end Three.TurnProject
