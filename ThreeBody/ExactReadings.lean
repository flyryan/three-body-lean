module

public import ThreeBody.ExactGeometry
public import ThreeBody.RadialDecision

/-! # Rational observables and their meaning over the reals -/
@[expose] public section
namespace ThreeBody.Exact
variable {n : ℕ}

def gain (Q V : Triple n) :=
  let a := dot (l Q) (l V)
  let b := dot (r Q) (r V)
  let c := dot (f Q) (f V)
  (x Q^2+y Q^2+z Q^2)*(a+b+c) - (x Q+y Q+z Q)*(x Q*a+y Q*b+z Q*c)

def score (Q : Triple n) := 3*det Q / ((x Q+y Q+z Q)/2)^2

theorem gain_cast (Q V : Triple n) :
    (gain Q V:ℝ) = Round.gain (embed Q) (embed V) := by
  rw [Round.gain_distances]
  unfold gain
  dsimp only
  push_cast
  simp only [x_cast,y_cast,z_cast,dot_cast,l,r,f,sub_cast]
  rfl

theorem score_cast (Q : Triple n) : (score Q:ℝ) = Round.score (embed Q) := by
  rw [Round.score,Round.half_eq]
  unfold score
  push_cast
  rw [x_cast,y_cast,z_cast,det_cast]
  rfl

namespace Parameters
variable (p : Parameters)

def relative (Q V : Triple n) :=
  p.ab*dot (l Q) (l V) + p.bc*dot (r Q) (r V) + p.ac*dot (f Q) (f V)

def size (Q : Triple n) := p.relative Q Q
def inward (Q V : Triple n) := -p.relative Q V
def shapeRate (Q V : Triple n) := p.factor * gain Q V / (2*det Q)

theorem relative_cast (Q V : Triple n) :
    (p.relative Q V:ℝ) = p.real.relative (embed Q) (embed V) := by
  unfold relative
  push_cast
  simp only [dot_cast,l,r,f,sub_cast,p.ab_cast,p.bc_cast,p.ac_cast]
  rfl

theorem size_cast (Q : Triple n) :
    (p.size Q:ℝ) = p.real.spread (embed Q) := p.relative_cast Q Q

theorem inward_cast (Q V : Triple n) :
    (p.inward Q V:ℝ) = p.real.inward (embed Q) (embed V) := by
  rw [inward,Rat.cast_neg,p.relative_cast]
  rfl

theorem shapeRate_cast (Q V : Triple n) :
    (p.shapeRate Q V:ℝ) = p.real.shapeRate (embed Q) (embed V) := by
  unfold shapeRate
  push_cast
  rw [p.factor_cast,gain_cast,det_cast]
  rfl

lemma size_pos {Q : Triple n} (h : regular Q = true) : 0 < p.size Q := by
  have H := Sundman.size_pos p.real (Sundman.ordinary_triangle p.real ((regular_iff Q).mp h))
  rw [← p.size_cast] at H
  exact_mod_cast H

def spin (Q V : Triple n) (i j : Fin n) :=
  p.ab*(l Q i*l V j-l V i*l Q j) +
  p.bc*(r Q i*r V j-r V i*r Q j) +
  p.ac*(f Q i*f V j-f V i*f Q j)

theorem spin_cast (Q V : Triple n) (i j : Fin n) :
    (p.spin Q V i j:ℝ) = p.real.angular (embed Q) (embed V)
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
  simp [spin,l,r,f,p.ab_cast,p.bc_cast,p.ac_cast,Masses.angular,Masses.relative,
    components,embed,point,EuclideanSpace.inner_single_right]
  ring

def hasSpin (Q V : Triple n) := decide (∃ i j : Fin n, p.spin Q V i j ≠ 0)

theorem spin_exclusion {Q V : Triple n} (h : p.hasSpin Q V = true) :
    ¬Sundman.EventuallyCollides p.real (embed Q) (embed V) := by
  rw [hasSpin,decide_eq_true_eq] at h
  obtain ⟨i,j,h⟩ := h
  have h' : (p.spin Q V i j:ℝ) ≠ 0 := by exact_mod_cast h
  rw [p.spin_cast] at h'
  exact Sundman.exclude_spin h'

end Parameters
end ThreeBody.Exact
