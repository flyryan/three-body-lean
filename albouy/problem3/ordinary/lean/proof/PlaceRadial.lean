import PlaceTest

/-! A constructive energy test at a proposed position. At the limiting energy take velocity zero. -/
namespace Three.Place
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval
variable {m : Data} {h : ℝ} {S : Set Snapshot} {r : Snapshot} {t : Edge}
  {q v : Triple} {a : ℝ} {x y : Point} {W T : V ℝ}


lemma kinetic (m : Data) (v : Triple) : 0≤m.kinetic v := by
  unfold Data.kinetic
  exact mul_nonneg (by norm_num) (add_nonneg
    (add_nonneg (mul_nonneg m.h₁.le (RealPhase.sq_nonneg _))
      (mul_nonneg m.h₂.le (RealPhase.sq_nonneg _)))
    (mul_nonneg m.h₃.le (RealPhase.sq_nonneg _)))

lemma room (e : m.energy q v=h) : 0≤h+m.potential q := by
  rw [←e,Data.energy,sub_add_cancel]
  exact Place.kinetic _ _

lemma radial (i : q.apart) (y : 0≤h+m.potential q) :
    ∃ v : Triple, m.Centered v ∧ m.energy q v=h ∧ ∃ a : ℝ, v.pair=a • q.pair := by
  have n : q.pair≠0 := by
    intro t
    have g := q.admissible.mpr i .x
    rw [RealPhase.dist,←Axial.edge,t,show sides (0:Point) .x=0 from rfl,zero_dot,Real.sqrt_zero] at g
    exact g rfl
  let c := RingHom.id ℝ
  let a := Real.sqrt (2*m.mass*(h+m.potential q)/weight m c q.pair q.pair)
  have o := Oval.positive m c n
  refine ⟨m.body (a • q.pair),m.body_centered _,?_,a,m.body_pair _⟩
  rw [Data.energy,sub_eq_iff_eq_add]
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero m.mass_pos.ne')
  rw [←ordinary m (m.body_centered _),body_pair,Oval.coeff,sym,Oval.coeff,←mul_assoc,←sq]
  unfold a
  rw [Real.sq_sqrt (div_nonneg (mul_nonneg (mul_pos two_pos m.mass_pos).le y) o.le),
    div_mul_cancel₀ _ o.ne']

end
end Three.Place
