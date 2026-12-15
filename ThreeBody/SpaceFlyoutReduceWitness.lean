module

public import ThreeBody.SpaceFlyoutReduceLiteral

/-! # Equations for independent reciprocal-cube witnesses -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open Tidal Tidal.Shooting Tidal.Shooting.Wave Wave.Sparse Wave.Numerical
namespace Tidal.Shooting.Reduce
variable {C : Config} {B X Y F G V : Jet} {P : Series}

theorem inverse (C : Config) (a : Jet) (q : Series) (B Y r H : Jet)
    (hB : normSix C a = B)
    (hY : sqr C (Jet.pure q) = Y)
    (hr : mul C B Y - Jet.rat 1 = r)
    (ha : allowed C a q r = true)
    (hH : mul C a (Jet.adjusted q r) = H) :
    Jet.attempt C a q = some H := by
  rw [←attempt_eq]
  unfold attempt residual
  rw [hB,hY,hr]
  dsimp only
  rw [ite_eq_left ha,hH]

/-- Uniform in the exterior parameter and in the instantaneous state. -/
def Outside (C : Config) (E : Exterior) : Prop :=
  ∀ {x : State} {p b : ℝ}, Region x p b → C.speed.Allows p → E.Valid C x b

theorem paired (C : Config) (L R : Jet) (A B : Series) (X Y F G : Jet)
    (hl : Jet.rat 1 - ratio C = L)
    (hr : Jet.rat 1 + ratio C = R)
    (hx : Jet.attempt C L A = some X)
    (hy : Jet.attempt C R B = some Y)
    (hf : (bundle C X Y).F = F) (hg : (bundle C X Y).G = G) :
    Outside C ⟨F,G⟩ := by
  rw [ratio_eq] at hl hr
  subst L R
  rw [←hf,←hg,bundle_eq]
  intro x p b h hp
  have h₀ : (Jet.rat 1).Holds C x b 1 := (Jet.rat_ok C x b 1).revalue (by simp)
  have hq := Jet.ratio_ok h hp
  exact Exterior.bundle_ok h hp (Jet.attempt_ok (h₀.sub hq) h hp hx)
    (Jet.attempt_ok (h₀.add hq) h hp hy)

def columns (t w a d c b r p : Jet) : Axis → Jet
  | .turn => t
  | .work => w
  | .left => a
  | .right => d
  | .barLeft => c
  | .barRight => b
  | .range => r
  | .pace => p

def Ready (C : Config) (v : Rates) : Prop :=
  ∀ {x : State} {p b : ℝ}, Region x p b → C.speed.Allows p → v.Valid C x b

theorem field (C : Config) (E : Exterior) (force : Jet) (q : Axis → Jet) (h : Outside C E)
    (hc : (init C E).force = force)
    (hv : ∀ i, (init C E).component i = q i) :
    Ready C ⟨force,q⟩ := by
  rw [←hc,←funext hv,init_eq]
  exact fun hx hp => Rates.init_ok (h hx hp) hx hp

end Tidal.Shooting.Reduce

end ThreeBody.Space
