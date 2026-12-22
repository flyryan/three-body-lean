import ExitFormLinear

/-! Distances, inverse distances and the common product. -/
namespace Three.ExitForm
noncomputable section
open RealPhase ExitWave ExitPlane ExitLine ExitKernel ExitAngle ExitImpulse ExitSensor 
variable {v b q : Point} {m : Data} {d s t δ g : ℝ} {f k : Point → Point → ℝ}


lemma length (e : 0<d) (v : Point) (i : Edge) :
    Rep d v (fun x _=>RealPhase.dist x i) := by
  refine ⟨sc d⁻¹ * rootVar i,fun x y r=>?_⟩
  have a : Apart ((d • x,y) : State).1 := PathForce.apart_smul e.ne' r.apart
  rw [map_mul,const_eval a,RealPhase.observe,rootVar,sample_eq a,at_C,value_ρ,
    PathForce.dist_smul,abs_of_pos e,inv_mul_cancel_left₀ e.ne']

lemma recip (e : 0<d) (v : Point) (i : Edge) :
    Rep d v (fun x _=>(RealPhase.dist x i)⁻¹) := by
  refine ⟨sc d * invVar i,fun x y r=>?_⟩
  have a : Apart ((d • x,y) : State).1 := PathForce.apart_smul e.ne' r.apart
  rw [map_mul,const_eval a,RealPhase.observe,invVar,sample_eq a,at_C,value_inv,
    PathForce.dist_smul,abs_of_pos e,mul_inv,←mul_assoc,mul_inv_cancel₀ e.ne',one_mul]

lemma ratio (e : 0<d) (v : Point) (i : Edge) :
    Rep d v (fun x _=>ExitAngle.size v x i) := by
  simp only [ExitAngle.size,div_eq_mul_inv]
  exact (length e v i).mul (const e _ _)

lemma inverse (e : 0<d) (v : Point) (i : Edge) :
    Rep d v (fun x _=>(ExitAngle.size v x i)⁻¹) := by
  simp only [ExitAngle.size,inv_div]
  simp only [div_eq_mul_inv]
  exact (const e _ _).mul (recip e v i)

lemma factor (e : 0<d) (v : Point) (i : Edge) :
    Rep d v (fun x _=>liftSq v x i) := by
  have u:=ratio e v i
  have w:=pos e v (moment v i)
  apply ((u.mul u).sub (w.mul w)).congr
  intro x _ _
  change ExitAngle.size v x i * ExitAngle.size v x i - center v x i * center v x i = _
  rw [←sq,←sq,size_sq,add_sub_cancel_left]

lemma rest (e : 0<d) (v : Point) (i : Edge) :
    Rep d v (fun x _=>other v x i) := by
  cases i
  · exact (factor e v .y).mul (factor e v .z)
  · exact (factor e v .x).mul (factor e v .z)
  · exact (factor e v .x).mul (factor e v .y)

theorem common (e : 0<d) (v : Point) : Rep d v (fun x _=>ExitSensor.product v x) :=
  ((factor e v .x).mul (factor e v .y)).mul (factor e v .z)

end
end Three.ExitForm
