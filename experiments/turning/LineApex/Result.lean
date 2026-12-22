module

public import LineApex.Scale

@[expose] public section
namespace LineApex
noncomputable section
open scoped Matrix Classical
open LineJet LineJet.Expr Finset


variable {R : Type} [CommRing R] {c : Clock R} {x y z : R}

lemma Clock.replaceY (u : c.first x y=0) :
    x*(-c.B)=c.H*y := by unfold first at u; linear_combination -u

lemma Clock.replaceZ (u : c.first x y=0) (v : c.second x y z=0) :
    x*(-c.V)=c.H*c.D*z := by
  unfold V
  unfold first at u
  unfold second at v
  linear_combination c.b*u-c.H*v

lemma Quadratic.substAt (f : Quadratic R) (u : c.first x y=0) :
    f.eval c.H (-c.B)*x^2=c.H^2*f.eval x y := by
  calc
    _=f.eval (c.H*x) (x*(-c.B)):=by unfold eval; ring
    _=f.eval (c.H*x) (c.H*y):=by rw [Clock.replaceY u]
    _=_:=by unfold eval; ring

lemma Mixed.kill (f : Mixed R) (u : c.first x y=0)
    (v : c.second x y z=0) (t : f.form x y z=0) :
    f.short c*x^2=0 := by
  rw [short,Quadratic.substAt _ u,f.project_eval c x y z v t, mul_zero]

lemma Mixed.detKill (f g : Mixed R) (u : c.first x y=0)
    (t : f.form x y z=0) (t' : g.form x y z=0) :
    f.det g c*x^3=0 := by
  have scale (q : Mixed R) :
      (q.g*c.H-q.h*c.B)*x=c.H*(q.g*x+q.h*y) := by
    unfold Clock.first at u
    linear_combination -q.h*u
  unfold form at t t'
  unfold det
  rw [show x^3=x^2*x by ring,sub_mul,←mul_assoc,←mul_assoc,
    mul_assoc _ (f.eval _ _),mul_assoc _ (g.eval _ _),
    Quadratic.substAt _ u,Quadratic.substAt _ u]
  have r:=scale f
  have s:=scale g
  linear_combination c.H^2*f.eval x y*s - c.H^2*g.eval x y*r +
    c.H^3*(g.g*x+g.h*y)*t - c.H^3*(f.g*x+f.h*y)*t'

lemma Cubic.kill (f : Cubic R) (u : c.first x y=0)
    (v : c.second x y z=0) (t : f.eval x y z=0) :
    f.last c*x^3=0 := by
  calc
    _=f.subst (c.H*x) (x*(-c.B)) (x*(-c.V)) c.D := by unfold last subst; ring
    _=f.subst (c.H*x) (c.H*y) (c.H*c.D*z) c.D := by
      rw [Clock.replaceY u,Clock.replaceZ u v]
    _=c.H^3*c.D^2*f.eval x y z := by unfold subst eval; ring
    _=0 := by rw [t,mul_zero]

def Conditions (c : Clock R) (f g : Mixed R) (l : Cubic R) : Prop :=
  f.short c=0 ∧ g.short c=0 ∧ l.last c=0 ∧ f.det g c=0 ∧ f.critical g c=0

/-- Even when both scale equations lose their leading coefficient,
only the common clock is cancelled. -/
theorem necessary [IsDomain R] {f g : Mixed R} {l : Cubic R} (h : x≠0)
    (u : c.first x y=0) (v : c.second x y z=0)
    (t : f.form x y z=0) (t' : g.form x y z=0) (m : l.eval x y z=0) :
    Conditions c f g l := by
  have w (k : R) (n : ℕ) (a : k*x^n=0) := (mul_eq_zero.mp a).resolve_right (pow_ne_zero _ h)
  refine ⟨w _ 2 (f.kill u v t),w _ 2 (g.kill u v t'),w _ 3 (l.kill u v m),
          w _ 3 (f.detKill g u t t'),w _ 3 ?_⟩
  exact Quadratic.kill _ _ x y (f.project_eval c x y z v t) (g.project_eval c x y z v t')

end

end LineApex
