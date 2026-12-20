import RulerPoint

/-! Along collinear positions the Newtonian relative accelerations are collinear too, including unequal masses. -/
namespace Three.Ruler
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}


lemma force (m : Data) (w : area r=0) :
    x r.1.pair ×₃ x (m.acceleration r.1).pair=0 ∧
    x r.1.pair ×₃ y (m.acceleration r.1).pair=0 := by
  have z : (r.1.b-r.1.a) ×₃ (r.1.c-r.1.a)=0 := by
    rw [←r.1.ez,at_z,r.1.ex,r.1.ey,cross_sum,cross_self,
      show (r.1.b-r.1.a) ×₃ (r.1.c-r.1.b)=0 from w,add_zero]
  have u : (r.1.b-r.1.a) ×₃ (r.1.c-r.1.b)=0 := w
  have neg (s t : V ℝ) : s ×₃ (-t)=-(s ×₃ t) := by
    rw [←neg_one_smul ℝ t,cross_scaled,neg_one_smul]
  simp only [x,y,Triple.pair,pack,Function.comp_def,Sum.elim_inl,
    Sum.elim_inr,Data.acceleration,Data.pull,cross_sum,cross_diff,cross_scaled,neg,
    u,z,cross_self,smul_zero,neg_zero,sub_zero,add_zero,and_self]

lemma Fixed.held (f : Fixed S) (v : ∀ r∈S, m.Valid r) (t j i) :
    line t j i∈equationsOf S ∧ m.derivative (line t j i)∈equationsOf S := by
  constructor
  · rintro _ ⟨r,k,rfl⟩
    obtain ⟨w,a,b⟩ := f _ k
    exact congrFun ((line_read (v r k) t j).trans (axes (x_ne (v r k)) w a b t j)) i
  rintro _ ⟨r,k,rfl⟩
  have w := (f _ k).1
  obtain ⟨a,b⟩ := force m w
  exact congrFun ((line_rate (v r k) t j).trans (axes (x_ne (v r k)) w a b t j)) i

end
end Three.Ruler
