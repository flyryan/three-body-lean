module

public import LineMoment.Cofactors

@[expose] public section
noncomputable section
namespace LineMoment

/-! The two remaining bivariate polynomials, in descending Horner order. -/
variable (u v : ℝ)

def weight : ℝ :=
    ((((((((10*u+
    (50*v+40))*u+
    ((110*v+175)*v+70))*u+
    (((136*v+330)*v+265)*v+70))*u+
    ((((98*v+340)*v+430)*v+225)*v+42))*u+
    (((((38*v+196)*v+372)*v+310)*v+111)*v+14))*u+
    ((((((6*v+57)*v+170)*v+218)*v+126)*v+29)*v+2))*u+
    (((((6*v+35)*v+72)*v+66)*v+26)*v+3)*v)*u+
    ((((2*v+8)*v+12)*v+8)*v+2)*v*v)

def margin : ℝ :=
    (((((((((((((((100*v+100)*v+100)*u+
    (((800*v+1600)*v+1600)*v+800))*u+
    ((((2900*v+8850)*v+12000)*v+8850)*v+2900))*u+
    (((((6260*v+26210)*v+47910)*v+47910)*v+26210)*v+6260))*u+
    ((((((8860*v+48450)*v+115600)*v+151905)*v+115600)*v+48450)*v+8860))*u+
    (((((((8500*v+59630)*v+182000)*v+306820)*v+306820)*v+182000)*v+59630)*v+8500))*u+
    ((((((((5500*v+49850)*v+193945)*v+414301)*v+529521)*v+414301)*v+193945)*v+49850)*v+5500))*u+
    (((((((((2300*v+27950)*v+140785)*v+381597)*v+616369)*v+616369)*v+381597)*v+140785)*v+27950)*v+2300))*u+
    ((((((((((560*v+10010)*v+68150)*v+238571)*v+488371)*v+616952)*v+488371)*v+238571)*v+68150)*v+10010)*v+560))*u+
    (((((((((((60*v+2050)*v+20810)*v+98150)*v+259323)*v+414931)*v+414931)*v+259323)*v+98150)*v+20810)*v+2050)*v+60))*u+
    ((((((((((180*v+3565)*v+24865)*v+88380)*v+182033)*v+230270)*v+182033)*v+88380)*v+24865)*v+3565)*v+180)*v)*u+
    (((((((((255*v+3395)*v+17780)*v+48820)*v+79030)*v+79030)*v+48820)*v+17780)*v+3395)*v+255)*v*v)*u+
    ((((((((180*v+1790)*v+7040)*v+14930)*v+19000)*v+14930)*v+7040)*v+1790)*v+180)*v*v*v)*u+
    (((((((60*v+400)*v+1160)*v+1900)*v+1900)*v+1160)*v+400)*v+60)*v*v*v*v)

set_option maxHeartbeats 2000000 in
lemma weight_pos (hu : 0<u) (hv : 0<v) : 0<weight u v := by
  unfold weight
  positivity

set_option maxHeartbeats 4000000 in
lemma margin_pos (hu : 0<u) (hv : 0<v) : 0<margin u v := by
  unfold margin
  positivity

set_option maxHeartbeats 2500000 in
lemma leading : A u v=2*u*v*(1+u)*weight u v := by
  unfold A L R K weight
  ring

lemma pos (hu : 0<u) (hv : 0<v) : 0<A u v := by
  rw [leading]
  have := weight_pos u v hu hv
  positivity

end LineMoment
