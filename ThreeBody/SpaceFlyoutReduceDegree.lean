module

public import ThreeBody.SpaceFlyoutReduceSeal

/-! # Distance factors recover two orders in the exterior field -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open Tidal Tidal.Shooting Tidal.Shooting.Wave Wave.Sparse Wave.Numerical
namespace Tidal.Shooting.Reduce
variable {C : Config} {x : State} {p b : ℝ} {z : ℂ}

def extendOrder (C : Config) : Config := ⟨C.speed,C.order + 2⟩
def distanceSq : Jet := Jet.pure (Series.term 2 1)

lemma distance_sq_val (x : State) : distanceSq.series.val x = (x.Z : ℂ)^2 := by
  rw [distanceSq,Jet.pure,Series.term_val,Row.one_val,mul_one]

/-- The degree of the exterior expansion need only be N - 2. The two
powers of the inverse range are present before the other operations. -/
lemma extend_mul {d : Jet} (h : d.Holds C x b z) (hx : Region x p b) (hp : C.speed.Allows p) :
    (Jet.mul (extendOrder C) distanceSq d).Holds (extendOrder C) x b ((x.Z:ℂ)^2*z) := by
  let A := extendOrder C
  have hs : A.speed.Allows p := hp
  have hq := Jet.cross_ok hx hs distanceSq.series d.series
  apply Jet.Holds.cut
  apply hq.widen
  rw [Jet.tally_eq,Jet.tally_eq,Rat.cast_add,Rat.cast_mul,
    show distanceSq.error = 0 from rfl, Rat.cast_zero, zero_mul, zero_add,
    Rat.cast_mul,←distance_sq_val,←mul_sub,norm_mul]
  have ha := Series.major (N:=2) hx hs distanceSq.series (by simp [distanceSq,Jet.pure,Series.term])
  refine (mul_le_mul ha h (norm_nonneg _) ((norm_nonneg _).trans ha)).trans ?_
  rw [mul_mul_mul_comm,←pow_add]
  change _ ≤ _ * b^(C.order+2+1)
  rw [show 2+(C.order+1) = C.order+2+1 by omega]

lemma extended_valid {a d : Jet} (hx : Region x p b) (hp : C.speed.Allows p)
    (ha : a.Holds C x b (pullC (1-x.ratio))) (hd : d.Holds C x b (pullC (1+x.ratio)))
    (hs : sqr (extendOrder C) Jet.distance = distanceSq) :
    (bundle (extendOrder C) a d).Valid (extendOrder C) x b := by
  rw [bundle_eq,Exterior.bundle,←sqr_eq,hs]
  refine ⟨extend_mul (ha.sub hd).cut hx hp,?_⟩
  apply ((extend_mul (ha.add hd).realPart hx hp).scale (-3/2)).revalue
  rw [State.G];push_cast;ring

theorem paired_extended (C : Config) (L R : Jet) (A B : Series) (X Y F G : Jet)
    (hl : Jet.rat 1 - ratio C = L)
    (hr : Jet.rat 1 + ratio C = R)
    (hx : Jet.attempt C L A = some X)
    (hy : Jet.attempt C R B = some Y)
    (hs : sqr (extendOrder C) Jet.distance = distanceSq)
    (hf : (bundle (extendOrder C) X Y).F = F)
    (hg : (bundle (extendOrder C) X Y).G = G) :
    Outside (extendOrder C) ⟨F,G⟩ := by
  rw [ratio_eq] at hl hr
  subst L R
  rw [←hf,←hg]
  intro x p b h hp
  have hu : C.speed.Allows p := hp
  have h₀ : (Jet.rat 1).Holds C x b 1 := (Jet.rat_ok C x b 1).revalue (by simp)
  have hq := Jet.ratio_ok h hu
  exact extended_valid h hu (Jet.attempt_ok (h₀.sub hq) h hu hx)
    (Jet.attempt_ok (h₀.add hq) h hu hy) hs

end Tidal.Shooting.Reduce

end ThreeBody.Space
