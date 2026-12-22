import RigidityEdgeFlow

/-! The pair-force matrix in the two consecutive differences. The force already includes G. -/
namespace Three.Rigidity
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction
variable {E : Type} [Field E] {m : Data} {g : ℝ →+* E} {D : E → E}
  {a b c d u v s t : E} {Q A U W : Idx → E} {f r j : Edge → E}
open Axial Ruler Sphere


variable (m g) (f : Edge → E)

def aa := -(g m.m₁+g m.m₂)*f .x-g m.m₃*f .z
def ab := g m.m₃*(f .y-f .z)
def ba := g m.m₁*(f .x-f .z)
def bb := -(g m.m₂+g m.m₃)*f .y-g m.m₁*f .z

def pull (Q : Idx → E) :=
  mix Q (aa m g f) (ab m g f) (ba m g f) (bb m g f)

lemma horizontal (Q : Idx → E) : Sphere.spin m g Q (pull m g f Q)=0 := by
  rw [pull,momentum]
  have i : skew m g (aa m g f) (ab m g f) (ba m g f) (bb m g f)=0 := by
    simp only [skew,aa,ab,ba,bb,map_mul]
    ring
  rw [i,zero_smul]

lemma common (t : E) (Q : Idx → E) :
    pull m g (fun _ => t) Q=(-(g m.mass)*t) • Q := by
  funext k
  rcases k with i|i <;>
    simp only [pull,mix,aa,ab,ba,bb,Data.mass,map_add,pack,Ruler.x,Ruler.y,Sum.elim_inl,
      Sum.elim_inr,Function.comp_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring

lemma pull_pair (s t : E) (j : Edge → E) (Q : Idx → E) :
    pull m g (s • f+t • j) Q=s • pull m g f Q+t • pull m g j Q := by
  funext k
  rcases k with i|i <;>
    simp only [pull,mix,aa,ab,ba,bb,pack,Sum.elim_inl,Sum.elim_inr,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring

end
end Three.Rigidity
