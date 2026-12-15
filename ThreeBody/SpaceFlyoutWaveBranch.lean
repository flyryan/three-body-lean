module

public import ThreeBody.SpaceFlyoutWaveBasis

/-! # Verifying an arbitrary candidate for the inverse cube -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open scoped ComplexConjugate
namespace Tidal.Shooting.Wave.Sparse
variable {s l p b e : ℝ} {x : State} {W : ℝ → State} {N : ℕ} {z w : ℂ}
namespace Jet
variable {C : Config} {a d : Jet}
def normSix (C : Config) (a : Jet) :=
  let f := mul C a.bar a
  mul C (sqr C f) f

def residual (C : Config) (a : Jet) (q : Series) :=
  mul C (normSix C a) (sqr C (pure q)) - rat 1

/-- A small residual in a squared equation selects the physical branch
only with the two additional size tests. -/
def allowed (C : Config) (a : Jet) (q : Series) (r : Jet) : Bool :=
  decide ((a-rat 1).cut.normCost C ≤ 1/4) &&
  decide ((pure q-rat 1).cut.normCost C ≤ 1/2) && r.cancel

def adjusted (q : Series) (r : Jet) : Jet := ⟨q,3*r.error⟩

lemma Holds.normSix (ha : a.Holds C x b z) (hx : Region x p b) (hp : C.speed.Allows p) :
    (normSix C a).Holds C x b ((conj z*z)^3) := by
  have hf := ha.bar.mul ha hx hp
  exact ((hf.sqr hx hp).mul hf hx hp).revalue (by ring)

lemma residual_ok (ha : a.Holds C x b z) (hx : Region x p b) (hp : C.speed.Allows p)
    (q : Series) : (residual C a q).Holds C x b ((conj z*z)^3*(q.val x)^2-1) :=
  (((ha.normSix hx hp).mul ((pure_val C x b q).sqr hx hp) hx hp).sub
    (rat_ok C x b 1)).revalue (by simp)

lemma select {q : Series} (ha : a.Holds C x b z) (hx : Region x p b) (hp : C.speed.Allows p)
    (hc : allowed C a q (residual C a q) = true) :
    (adjusted q (residual C a q)).Holds C x b (1/(‖z‖:ℂ)^3) := by
  simp only [allowed,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hl : ‖z-1‖ ≤ 1/4 := by
    simpa using (ha.sub (rat_ok C x b 1)).cut.small hx hp hc.1.1
  have hr : ‖q.val x-1‖ ≤ 1/2 := by
    simpa using ((pure_val C x b q).sub (rat_ok C x b 1)).cut.small hx hp hc.1.2
  have hm := (residual_ok ha hx hp q).residual hc.2
  rw [Holds,adjusted]
  simp only [Rat.cast_mul,Rat.cast_ofNat,mul_assoc]
  rw [norm_sub_rev]
  exact (inverse_estimate hl hr).trans (mul_le_mul_of_nonneg_left hm (by norm_num))

def attempt (C : Config) (a : Jet) (q : Series) : Option Jet :=
  let r := residual C a q
  if allowed C a q r then some (mul C a (adjusted q r)) else none

lemma attempt_ok {q : Series} (ha : a.Holds C x b z)
    (hx : Region x p b) (hp : C.speed.Allows p) (hc : attempt C a q = some d) :
    d.Holds C x b (pullC z) := by
  unfold attempt at hc
  dsimp only at hc
  split at hc
  next he =>
    cases hc
    exact (ha.mul (select ha hx hp he) hx hp).revalue (by rw [pullC];ring)
  contradiction

end Jet

end Tidal.Shooting.Wave.Sparse

end ThreeBody.Space
