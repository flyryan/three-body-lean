module

public import ThreeBody.SpaceRarityArc

/-! # One linear solve for the first and second logarithmic derivatives -/
@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Arc

/-- Right sides and solutions use three scalars in the same order. -/
structure Triple (S : Type) where
  u : S
  v : S
  w : S

def c₀ (t : ℝ) := 150*t-36
def c₁ (t : ℝ) := t*(50*t-36)

def lever (n r t : ℝ) := r+n*c₁ t

def pivot (a n r t d : ℝ) :=
  r*n-2*a*(n*c₀ t+lever n r t*skew t d)

def solve (a n r t d : ℝ) (y : Triple ℝ) : Triple ℝ :=
  let b := y.u/den t d
  let u := (2*a*(lever n r t*b+n*y.v)+y.w)/pivot a n r t d
  let v := skew t d*u+b
  ⟨u,v,c₀ t*u+c₁ t*v+y.v⟩

def force (a n r t d : ℝ) : Triple ℝ :=
  ⟨(525*a-225)*d-(375-1050*d)*t*n,
   t*(-30+150*a+(100*t-36)*n),
   -4*a*r*n⟩

def repeatForce (a n r t d : ℝ) (x : Triple ℝ) : Triple ℝ :=
  ⟨(525*a-225)*d+1050*d*x.u-(375-2100*d)*t*n-2*(375-1050*d)*t*x.v,
   t*(-30+150*a+(200*t-36)*n+300*x.u+2*(100*t-36)*x.v),
   4*a*x.w*x.v-(4*a-x.u)*(r*x.v+n*x.w)-4*r*n*x.u⟩

def rate (a n r t d : ℝ) := solve a n r t d (force a n r t d)

def bend (a n r t d : ℝ) :=
  solve a n r t d (repeatForce a n r t d (rate a n r t d))

structure System (a n r t d : ℝ) (x y : Triple ℝ) : Prop where
  second : den t d*x.v=(525*d-125)*x.u+y.u
  third : x.w=c₀ t*x.u+c₁ t*x.v+y.v
  first : n*r*x.u=2*a*(r*x.v+n*x.w)+y.w

variable {k t a n r : ℝ} {x y : Triple ℝ}

lemma pivot_pos (h : Zone k t) (ha : 0<a) (hn : 0<n) (hr : 0<r) :
    0<pivot a n r t (k*t) := by
  have hp : n*c₀ t+lever n r t*skew t (k*t)<0 := by
    have he : n*c₀ t+lever n r t*skew t (k*t) =
        n*slope t (k*t)+r*skew t (k*t) := by unfold c₀ lever c₁ slope; ring
    rw [he]
    exact add_neg (mul_neg_of_pos_of_neg hn h.slope_neg) (mul_neg_of_pos_of_neg hr h.skew_neg)
  exact sub_pos.mpr ((mul_neg_of_pos_of_neg (by positivity : 0<2*a) hp).trans (mul_pos hr hn))

lemma System.answer (h : System a n r t (k*t) x y)
    (hc : Zone k t) (ha : 0<a) (hn : 0<n) (hr : 0<r) :
    x=solve a n r t (k*t) y := by
  have hv : x.v=skew t (k*t)*x.u+y.u/den t (k*t) := by
    have hd := hc.denom
    unfold skew
    field_simp
    linear_combination h.second
  have hu : x.u=(2*a*(lever n r t*(y.u/den t (k*t))+n*y.v)+y.w)/pivot a n r t (k*t) := by
    apply (eq_div_iff (pivot_pos hc ha hn hr).ne').mpr
    unfold pivot lever
    linear_combination h.first + 2*a*n*h.third + 2*a*(r+n*c₁ t)*hv
  unfold solve
  dsimp only
  rw [←hu,←hv,←h.third]

end Arc

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
