module

public import ThreeBody.SpaceRarityTerms

/-! # Fast localization with exact dyadic endpoint semantics -/
@[expose] public section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
namespace Rarity

namespace Hull

def bden (t d : Hull) := 63+(375-525*d)*t

def bshare (a t d : Hull) := ((525*d-125)*a-225*d+75)/bden t d

def bpress (a n t : Hull) := 1-36*(a+t*n)+10*t*(15*a+5*(t*n)-3)

def bscale (a n t d : Hull) := 278784*a*t*(4*d-3*t)^3-25*(n*bpress a n t)^2

def bswing (a n t d : Hull) := bP4 a n t*bP7 a n t d-bP5 a n t*bP6 a n t d

def bcost (a n t d : Hull) :=
  let l := bP6 a n t d
  let h := bP7 a n t d
  bP9 a n t*h*h-bP10 a n t*h*l+bP11 a n t*l*l


def inside (T D : Hull) : Bool :=
  decide (Hull.unit+256*T.b<256*T.a ∧ 2048*(T.a+T.c)<29*Hull.unit+2048*T.b ∧
    64*(D.a+D.c)<7*Hull.unit+64*D.b)


def discard (a t d : Hull) : Bool :=
  let n := bshare a t d
  inside t d || ((bden t d).above &&
    (n.below || (bpress a n t).below || (bscale a n t d).misses ||
     (bP3 a n t d).below ||
     ((bP8 a n t d).misses && ((bswing a n t d).misses ||
        (bcost a n t d*bP8 a n t d).above))))


lemma band_inside (T D : Hull) : inside T D = Arc.inside T.band D.band := by
  apply Bool.eq_iff_iff.mpr
  unfold inside Arc.inside
  rw [decide_eq_true_eq,decide_eq_true_eq]
  norm_num only [band,unit,Band.unit]
  omega

lemma band_den (t d : Hull) : (bden t d).band=Arc.bden t.band d.band := by
  simp only [bden,Arc.bden,band_mul,band_add,band_sub]
  rfl

lemma band_share (a t d : Hull) (h : 0<(bden t d).band.lo) :
    (bshare a t d).band=Arc.bshare a.band t.band d.band := by
  unfold bshare Arc.bshare
  rw [band_div _ _ h,band_den]
  simp only [band_mul,band_add,band_sub]
  rfl

lemma band_press (a n t : Hull) :
    (bpress a n t).band=Arc.bpress a.band n.band t.band := by
  simp only [bpress,Arc.bpress,band_mul,band_add,band_sub]
  rfl

lemma band_scale (a n t d : Hull) :
    (bscale a n t d).band=Arc.bscale a.band n.band t.band d.band := by
  simp only [bscale,Arc.bscale,band_mul,band_sub,band_pow,band_press]
  rfl

lemma band_swing (a n t d : Hull) :
    (bswing a n t d).band=Arc.bswing a.band n.band t.band d.band := by
  simp only [bswing,Arc.bswing,band_mul,band_sub,band_P4,band_P5,band_P6,band_P7]

lemma band_cost (a n t d : Hull) :
    (bcost a n t d).band=Arc.bcost a.band n.band t.band d.band := by
  simp only [bcost,Arc.bcost,band_mul,band_add,band_sub,band_P6,band_P7,band_P9,
    band_P10,band_P11]

def flag (a n t d : Hull) :=
  n.below || (bpress a n t).below || (bscale a n t d).misses ||
    (bP3 a n t d).below ||
    ((bP8 a n t d).misses && ((bswing a n t d).misses ||
      (bcost a n t d*bP8 a n t d).above))

def flagB (a n t d : Band) :=
  n.below || (Arc.bpress a n t).below || (Arc.bscale a n t d).misses ||
    (Narrow.bP3 a n t d).below ||
    ((Narrow.bP8 a n t d).misses && ((Arc.bswing a n t d).misses ||
      (Arc.bcost a n t d*Narrow.bP8 a n t d).above))

lemma band_flag (a n t d : Hull) : flag a n t d=flagB a.band n.band t.band d.band := by
  simp only [flag,flagB,band_above,band_below,band_misses,
    band_scale,band_press,band_P3,band_P8,band_swing,band_mul,band_cost]

lemma gate {a b c d : Bool} (hab : a=b) (h : a=true → c=d) : (a&&c)=(b&&d) := by
  subst b
  cases a
  · rfl
  exact h rfl

lemma guarded (x : Hull) (y : Band) (f g : Bool) (he : x.band=y)
    (h : 0<x.band.lo → f=g) : (x.above && f)=(y.above && g) := by
  subst y
  apply gate (band_above x)
  intro hp
  rw [band_above] at hp
  exact h (of_decide_eq_true hp)

lemma lift_flag (a t d : Hull) :
    ((bden t d).above && flag a (bshare a t d) t d) =
    ((Arc.bden t.band d.band).above &&
      flagB a.band (Arc.bshare a.band t.band d.band) t.band d.band) := by
  exact guarded (bden t d) (Arc.bden t.band d.band) (flag a (bshare a t d) t d)
    (flagB a.band (Arc.bshare a.band t.band d.band) t.band d.band)
    (band_den t d) (fun hn => (band_flag a (bshare a t d) t d).trans
      (congrArg (fun n => flagB a.band n t.band d.band) (band_share a t d hn)))

theorem band_discard (a t d : Hull) :
    discard a t d=Arc.discard a.band t.band d.band := by
  have hb := congrArg₂ Bool.or (band_inside t d) (lift_flag a t d)
  dsimp only [discard,Arc.discard,flag,flagB] at hb ⊢
  exact hb

end Hull

end Rarity
end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.Resolution
