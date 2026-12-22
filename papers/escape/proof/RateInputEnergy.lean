import RateInputSetup

/-! The energy equality uses only polynomial terms on the distance equations. -/
namespace Three.RateInput
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction MvPolynomial Set Filter Topology 
variable {q v : Triple} {m : Data} {h : ℝ} {S : Set Snapshot} {ℓ : V ℝ}


def scalar : ℝ →+* Test := C.comp C

lemma scalar_eq (q : Triple) (x : Vars → ℝ) :
    (read q x).comp scalar=RingHom.id ℝ := by
  apply RingHom.ext
  intro a
  simp only [RingHom.comp_apply,scalar,read,eval₂Hom_C,eval_C,RingHom.id_apply]

def kin (m : Data) : Test := Oval.weight m scalar rate rate

lemma kin_eq (q : Triple) (x : Vars → ℝ) (m : Data) :
    read q x (kin m)=2*m.mass*m.kinetic (m.body (lift x)) := by
  have a : read q x ∘ rate=lift x := funext (rate_read q x)
  have u:=Oval.ordinary m (m.body_centered (lift x))
  rw [m.body_pair] at u
  rw [kin,Oval.mapWeight,scalar_eq,a]
  exact u

def term (m : Data) (e : Edge) : Test :=
  scalar (m.coupling e)*X (.inr e)^2

lemma term_eq {x : Vars → ℝ} (a : correct q x) (m : Data) (e : Edge) :
    read q x (term m e)=m.coupling e / RealPhase.dist q.pair e := by
  rw [term,map_mul,map_pow,div_eq_mul_inv,←scales a]
  have k := DFunLike.congr_fun (scalar_eq q x) (m.coupling e)
  exact congrArg₂ (· * ·) k (by rw [read,eval₂Hom_X'];rfl)

def energyTest (m : Data) (h : ℝ) : Test :=
  kin m - scalar (2*m.mass)*(scalar h + (term m .x+term m .y+term m .z))

lemma energy_eq {x : Vars → ℝ} (a : correct q x) (m : Data) (h : ℝ) :
    read q x (energyTest m h)=0 ↔ m.energy q (m.body (lift x))=h := by
  have k (t) : read q x (scalar t)=t := DFunLike.congr_fun (scalar_eq q x) t
  rw [energyTest,map_sub,map_mul,map_add,map_add,map_add,k,k,
    term_eq a,term_eq a,term_eq a,kin_eq,sub_eq_zero,
    mul_right_inj' (mul_ne_zero (by norm_num) m.mass_pos.ne'),energy,sub_eq_iff_eq_add]
  rw [q.dist_x,q.dist_y,q.dist_z]
  rfl

end
end Three.RateInput
