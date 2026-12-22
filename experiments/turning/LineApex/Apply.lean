module

public import LineApex.Result
public import LineApex.Height

@[expose] public section
namespace LineApex
noncomputable section
open scoped Matrix Classical
open LineJet LineJet.Expr Finset

open LineRibbon (weigh lift s7 b7 v8 f8 u8 a9 b9 c9 d9 e9 a10 b10 c10 d10 e10 f10 h6)

variable {R : Type} [CommRing R]

def setup (v : ℕ → R) : Clock R :=
  ⟨weigh 1 v 0 s7, weigh 1 v 1 b7, weigh 1 v 0 v8, weigh 1 v 1 f8, weigh 1 v 0 u8⟩

def early (v : ℕ → R) : Mixed R :=
  ⟨⟨weigh 1 v 0 a9, weigh 1 v 1 b9, weigh 1 v 2 c9⟩, weigh 1 v 0 d9, weigh 1 v 1 e9⟩

def corrected (v : ℕ → R) : Mixed R :=
  ⟨⟨weigh 1 v 0 a10, weigh 1 v 1 b10, weigh 1 v 2 c10⟩,
   weigh 1 v 0 d10 + 5370*weigh 1 v 0 v8, weigh 1 v 1 e10 + 5370*weigh 1 v 1 f8⟩

/-- Row six cancels the last square in row ten with one multiple of row eight.
This also works if the coefficient of the axial weight is zero. -/
lemma correct (v : ℕ → R) (x y z : R)
    (h : weigh 1 v 0 h6=0) (s : (setup v).second x y z=0)
    (t : LineRibbon.conic (weigh 1 v 0 a10) (weigh 1 v 1 b10) (weigh 1 v 2 c10)
      (weigh 1 v 0 d10) (weigh 1 v 1 e10) x y z+(weigh 1 v 0 f10)*z^2=0) :
    (corrected v).form x y z=0 := by
  have d:=LineRibbon.Review.eliminate 1 v h
  simp only [Mixed.form,Quadratic.eval,corrected]
  simp only [setup,Clock.second] at s
  unfold LineRibbon.conic at t
  linear_combination t+5370*z*s-z^2*d

def Tests (v w : ℕ → R) : Prop :=
  weigh 1 v 0 h6=0 ∧ Conditions (setup v) (early v) (corrected v) (eleven w)

/-- In zero shear all five homogeneous scale eliminants through order eleven
vanish at the moments of the actual orbit. Only two nonzero quantities are
used, the clock parameter and the squared transverse scale. -/
theorem tests {s : Data} {x : Positions} (e : Entry s) (w : Law s x)
    (a : s.a≠0) (b : s.wide≠0) :
    Tests (lift s 1) (readings s) := by
  have h:=LineRibbon.use6 e w a b (one_mul s.wide)
  have q : (setup (lift s 1)).second (s.a^2) s.wide s.high=0 :=
    LineRibbon.use8 e w a b (one_mul s.wide)
  refine ⟨h,necessary (pow_ne_zero 2 a) (LineRibbon.use7 e w a b (one_mul s.wide)) q ?_
    (correct _ _ _ _ h q (LineRibbon.use10 e w a b (one_mul s.wide))) (use11 e w a b)⟩
  have y:=LineRibbon.use9 e w a b (one_mul s.wide)
  simp only [Mixed.form,Quadratic.eval,early]
  unfold LineRibbon.conic at y
  linear_combination y

end

end LineApex
