module

public import ThreeBody.SpaceRarityCover
public import ThreeBody.SpaceRarityTest

/-! # Enclosing the three linear response coordinates -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Hull
open Rarity.Arc

def skew (t d : Hull) := (525*d-125)/bden t d
def c₀ (t : Hull) := 150*t-36
def c₁ (t : Hull) := t*(50*t-36)

def lever (n r t : Hull) := r+n*c₁ t

def pivot (a n r t d : Hull) :=
  r*n-2*a*(n*c₀ t+lever n r t*skew t d)

def solve (a n r t d : Hull) (y : Triple Hull) : Triple Hull :=
  let b := y.u/bden t d
  let u := (2*a*(lever n r t*b+n*y.v)+y.w)/pivot a n r t d
  let v := skew t d*u+b
  ⟨u,v,c₀ t*u+c₁ t*v+y.v⟩

def force (a n r t d : Hull) : Triple Hull :=
  ⟨(525*a-225)*d-(375-1050*d)*t*n,
   t*(-30+150*a+(100*t-36)*n),
   -4*a*r*n⟩

def repeatForce (a n r t d : Hull) (x : Triple Hull) : Triple Hull :=
  ⟨(525*a-225)*d+1050*d*x.u-(375-2100*d)*t*n-2*(375-1050*d)*t*x.v,
   t*(-30+150*a+(200*t-36)*n+300*x.u+2*(100*t-36)*x.v),
   4*a*x.w*x.v-(4*a-x.u)*(r*x.v+n*x.w)-4*r*n*x.u⟩

def rate (a n r t d : Hull) := solve a n r t d (force a n r t d)

def bend (a n r t d : Hull) :=
  solve a n r t d (repeatForce a n r t d (rate a n r t d))

structure Encloses (x : Triple Hull) (p : Triple ℝ) : Prop where
  u : x.u.holds p.u
  v : x.v.holds p.v
  w : x.w.holds p.w

variable {A N R T D : Hull} {a n r t d : ℝ}

lemma den_ok (ht : T.holds t) (hd : D.holds d) : (bden T D).holds (Arc.den t d) :=
  plus_ok (num 63) (times_ok (sub_ok (num 375) (times_ok (num 525) hd)) ht)

lemma share_ok (ha : A.holds a) (ht : T.holds t) (hd : D.holds d)
    (he : (bden T D).above=true) : (bshare A T D).holds (Arc.share a t d) :=
  div_ok (plus_ok (sub_ok (times_ok (sub_ok (times_ok (num 525) hd)
    (num 125)) ha) (times_ok (num 225) hd)) (num 75)) (den_ok ht hd) he

lemma press_ok (ha : A.holds a) (hn : N.holds n) (ht : T.holds t) :
    (bpress A N T).holds (Arc.press a n t) :=
  plus_ok (sub_ok first (times_ok (num 36) (plus_ok ha (times_ok ht hn))))
    (times_ok (times_ok (num 10) ht) (sub_ok (plus_ok (times_ok (num 15) ha)
      (times_ok (num 5) (times_ok ht hn))) (num 3)))

lemma skew_ok (ht : T.holds t) (hd : D.holds d) (he : (bden T D).above=true) :
    (skew T D).holds (Arc.skew t d) :=
  div_ok (sub_ok (times_ok (num 525) hd) (num 125)) (den_ok ht hd) he

lemma c₀_ok (ht : T.holds t) : (c₀ T).holds (Arc.c₀ t) :=
  sub_ok (times_ok (num 150) ht) (num 36)

lemma c₁_ok (ht : T.holds t) : (c₁ T).holds (Arc.c₁ t) :=
  times_ok ht (sub_ok (times_ok (num 50) ht) (num 36))

lemma lever_ok (hn : N.holds n) (hr : R.holds r) (ht : T.holds t) :
    (lever N R T).holds (Arc.lever n r t) := plus_ok hr (times_ok hn (c₁_ok ht))

lemma pivot_ok (ha : A.holds a) (hn : N.holds n) (hr : R.holds r)
    (ht : T.holds t) (hd : D.holds d) (he : (bden T D).above=true) :
    (pivot A N R T D).holds (Arc.pivot a n r t d) :=
  sub_ok (times_ok hr hn) (times_ok (times_ok (num 2) ha)
    (plus_ok (times_ok hn (c₀_ok ht)) (times_ok (lever_ok hn hr ht) (skew_ok ht hd he))))

lemma solve_ok {Y : Triple Hull} {y : Triple ℝ} (ha : A.holds a) (hn : N.holds n)
    (hr : R.holds r) (ht : T.holds t) (hd : D.holds d) (hy : Encloses Y y)
    (he : (bden T D).above=true) (hp : (pivot A N R T D).above=true) :
    Encloses (solve A N R T D Y) (Arc.solve a n r t d y) := by
  have hb := div_ok hy.u (den_ok ht hd) he
  have hu := div_ok (plus_ok (times_ok (times_ok (num 2) ha)
    (plus_ok (times_ok (lever_ok hn hr ht) hb) (times_ok hn hy.v))) hy.w)
    (pivot_ok ha hn hr ht hd he) hp
  have hv := plus_ok (times_ok (skew_ok ht hd he) hu) hb
  exact ⟨hu,hv,plus_ok (plus_ok (times_ok (c₀_ok ht) hu) (times_ok (c₁_ok ht) hv)) hy.v⟩

end Hull

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
