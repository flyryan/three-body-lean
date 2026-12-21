module

public import LineGrain.Bound

@[expose] public section
namespace LineGrain
noncomputable section
open LineRadial LineVary LineBuild PowerSeries Finset
variable {K : Type} [Field K] [CharZero K]
variable {I : Type} [Fintype I] {d : Table I K} {y : Flight I (Biv K)} {n : ℕ}

omit [CharZero K] [Fintype I]

lemma axial (f : Free y) (d : Table I K) (i : I) :
    Budget 1 (lane (push pin d) y.u i - 1) := by
  rw [lane,show ∀ x a b : PS K,x+a+b-1=(x-1)+a+b by intros;ring1]
  exact (f.ux.add (Budget.pin_mul (d.t i) f.uy)).add (Budget.pin_mul (d.s i) f.uz)

lemma lateral (f : Free y) (d : Table I K) (i : I) :
    Budget 2 (lane (push pin d) y.m i - C (pin (d.t i))*X) := by
  change Budget 2 (y.m.x+C (pin (d.t i))*y.m.y+C (pin (d.s i))*y.m.z-C (pin (d.t i))*X)
  rw [show ∀ x y z a b : PS K,x+a*y+b*z-a*X=x+a*(y-X)+b*z by intros;ring1]
  exact (f.mx.add (Budget.pin_mul (d.t i) f.my)).add (Budget.pin_mul (d.s i) f.mz)

lemma vertical (f : Free y) (d : Table I K) (i : I) :
    Budget 2 (lane (push pin d) y.z i-X) := by
  rw [lane,show ∀ x a b : PS K,x+a+b-X=(x-X)+a+b by intros;ring1]
  exact (f.zx.add (Budget.pin_mul (d.t i) f.zy)).add (Budget.pin_mul (d.s i) f.zz)

lemma quadr {x a : PS K} {k : ℤ} (l : Budget k x) (r : Budget k a)
    (v : Budget (k+1) (x-a)) : Budget (2*k+1) (x^2-a^2) := by
  rw [sq_sub_sq]
  exact (l.add r).prod v (by omega)

def strain (c : K) := height K + width K * (pin c)^2
def straight (c : K) : PS K := 1+C (strain c)*X^2

lemma strip (d : Table I K) (f : Free y) (i : I) : Budget 1
    (rad (push pin d) y (width K) (height K) i - straight (d.t i)) := by
  have a:=quadr (f.u.edge d i) Budget.one (axial f d i)
  have b:=Budget.factor Cap.wide
    (quadr (f.m.edge d i) (Budget.pin_mul (d.t i) Budget.clock) (lateral f d i))
    (show (2:ℤ)+1≤2*1+1 by decide)
  have c:=Budget.factor Cap.high (quadr (f.z.edge d i) Budget.clock (vertical f d i))
    (show (2:ℤ)+1≤2*1+1 by decide)
  refine Eq.mpr (congrArg (Budget 1) ?_) ((a.add b).add c)
  rw [rad,straight,strain,map_add,map_mul,map_pow]
  ring1

end

end LineGrain
