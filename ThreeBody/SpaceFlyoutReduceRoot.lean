module

public import ThreeBody.SpaceFlyoutReduceTrim

/-! # Structural inverse norm and branch check -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open Tidal Tidal.Shooting Tidal.Shooting.Wave Wave.Sparse Wave.Numerical
namespace Tidal.Shooting.Reduce
def normSix (C : Config) (a : Jet) :=
  let f := mul C a.bar a
  mul C (sqr C f) f

lemma normSix_eq : normSix = Jet.normSix := by
  funext C a
  unfold normSix
  simp only [mul_eq,sqr_eq]
  rfl

def residual (C : Config) (a : Jet) (q : Series) :=
  mul C (normSix C a) (sqr C (Jet.pure q)) - Jet.rat 1

lemma residual_eq : residual = Jet.residual := by
  funext C a q
  unfold residual
  simp only [mul_eq,normSix_eq,sqr_eq]
  rfl

def allowed (C : Config) (a : Jet) (q : Series) (r : Jet) : Bool :=
  decide ((cut (a-Jet.rat 1)).normCost C ≤ 1/4) &&
  decide ((cut (Jet.pure q-Jet.rat 1)).normCost C ≤ 1/2) && cancel r

lemma allowed_eq : allowed = Jet.allowed := by
  funext C a q r
  unfold allowed
  simp only [cut_eq,cancel_eq]
  rfl

def attempt (C : Config) (a : Jet) (q : Series) : Option Jet :=
  let r := residual C a q
  if allowed C a q r then some (mul C a (Jet.adjusted q r)) else none

lemma attempt_eq : attempt = Jet.attempt := by
  funext C a q
  unfold attempt
  simp only [residual_eq,allowed_eq,mul_eq]
  rfl

def improve (C : Config) (B : Jet) : ℕ → Series
  | 0 => (Jet.rat 1).series
  | n+1 =>
    let V : Config := {C with order := min C.order (2^(n+1)-1)}
    let q := Jet.pure (improve C B n)
    let h := Jet.rat 3 - mul V B (sqr V q)
    (Jet.scale (1/2) (mul V q h)).series

lemma improve_eq : improve = Jet.improve := by
  funext C B n
  induction n with
  | zero => rfl
  | succ n ih => simp only [improve,Jet.improve,ih,mul_eq,sqr_eq]

def gravity (C : Config) (a : Jet) : Option Jet :=
  attempt C a (improve C (normSix C a) (C.order.log2+1))

lemma gravity_eq : gravity = Jet.gravity := by
  funext C a
  unfold gravity
  simp only [attempt_eq,improve_eq,normSix_eq]
  rfl

def ratio (C : Config) := Jet.scale (1/2) (mul C Jet.distance (sqr C Jet.pos))

lemma ratio_eq : ratio = Jet.ratio := by
  funext C
  unfold ratio
  simp only [mul_eq,sqr_eq]
  rfl

end Tidal.Shooting.Reduce

end ThreeBody.Space
