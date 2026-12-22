module
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Eventual equality and the seven final motions

This comparison uses only the scalar predicates. It imposes no dynamics.
The declarations through Reading are the published definitions.
-/
@[expose] public section
noncomputable section
open Filter
open scoped Topology
namespace ThreeBody

structure Masses where
  m₁ : ℝ
  m₂ : ℝ
  m₃ : ℝ
  G : ℝ
  h₁ : 0 < m₁
  h₂ : 0 < m₂
  h₃ : 0 < m₃
  grav : 0 < G

namespace Masses
variable (M : Masses)
def total := M.m₁ + M.m₂ + M.m₃
end Masses

namespace Space.Tidal.Ejection.Cycle
def masses (M : Masses) : Masses :=
  ⟨M.m₂,M.m₃,M.m₁,M.G,M.h₂,M.h₃,M.h₁,M.grav⟩
end Space.Tidal.Ejection.Cycle
end ThreeBody

namespace ThreeBody

namespace Sundman

def weight (M : Masses) :=
  M.m₁*M.m₂/M.total + M.m₂*M.m₃/M.total + M.m₁*M.m₃/M.total

def kappa (M : Masses) := M.G*M.total*(weight M)*Real.sqrt (weight M)

end Sundman

namespace Space.Tidal

def gm (M : Masses) := M.G*(M.m₂+M.m₃)

end Space.Tidal
namespace Space.Flyout

def innerMass (M : Masses) : ℝ := M.m₂*M.m₃/(M.m₂+M.m₃)

def outerMass (M : Masses) : ℝ := M.m₁*(M.m₂+M.m₃)/M.total

end Space.Flyout

namespace Space.Tidal.LongRange
open Flyout (innerMass outerMass)
open Sundman (kappa)
namespace Channel

def signature (M : Masses) := innerMass M ^ 3 * (9/2 * gm M)^2

end Channel
namespace Inertia
open Channel (signature)
open Ejection.Cycle (masses)

def Listed (M N : Masses) : Prop := N = M ∨ N = masses M ∨ N = masses (masses M)

def marker (M : Masses) := (M.G*M.total)^2 * outerMass M ^ 3

def Logarithmic (p : ℝ → ℝ) (a b : ℝ) :=
  Tendsto (fun t => (p t-a*t^2)/(2*t*Real.log t)) atTop (𝓝 b)

/-- Cube the centred residual to avoid taking fractional powers. -/
def Fractional (p : ℝ → ℝ) (a c : ℝ) :=
  Tendsto (fun t => (p t-a*t^2)^3 / t^4) atTop (𝓝 c)

def BoundMark (M : Masses) (p : ℝ → ℝ) :=
  ∃ a > 0, ∃ b > 0, Logarithmic p a b ∧ a*b^2 = marker M

/-- One escape at positive speed and one parabolic pair. -/
def MixedMark (M : Masses) (p : ℝ → ℝ) :=
  ∃ a > 0, Fractional p a (signature M)

/-- Three distinct velocity limits. -/
def FastMark (M : Masses) (p : ℝ → ℝ) :=
  ∃ a > 0, ∃ b > 0, Logarithmic p a b ∧ kappa M ^ 2 ≤ a*b^2

/-- Three mutually parabolic separations. -/
def SlowMark (M : Masses) (p : ℝ → ℝ) :=
  ∃ c ≥ (9/2*kappa M)^2, Fractional p 0 c

/-- One parabolic escape from a bounded pair. -/
def DriftMark (M : Masses) (p : ℝ → ℝ) :=
  Fractional p 0 ((9/2)^2 * marker M)

inductive Mode where
  | confined
  | oscillatory
  | hyperbolic
  | parabolic
  | hyperbolicElliptic (mass : ℝ)
  | hyperbolicParabolic (mass : ℝ)
  | parabolicElliptic (mass : ℝ)

inductive UnboundedTrace (M : Masses) (p : ℝ → ℝ) : Mode → Prop where
  | fast : FastMark M p → UnboundedTrace M p .hyperbolic
  | slow : SlowMark M p → UnboundedTrace M p .parabolic
  | bound {N : Masses} : Listed M N → BoundMark N p → UnboundedTrace M p (.hyperbolicElliptic N.m₁)
  | mixed {N : Masses} : Listed M N → MixedMark N p → UnboundedTrace M p (.hyperbolicParabolic N.m₁)
  | drift {N : Masses} : Listed M N → DriftMark N p → UnboundedTrace M p (.parabolicElliptic N.m₁)

def Limited (p : ℝ → ℝ) := ∃ a : ℝ, ∀ᶠ t in atTop, p t ≤ a

def Visits (p : ℝ → ℝ) :=
  ∃ b : ℝ, ∀ R T : ℝ, ∃ s > T, ∃ t > s, R < p s ∧ p t ≤ b

def Reading (M : Masses) (p : ℝ → ℝ) (m : Mode) : Prop :=
  (m = .confined ∧ Limited p) ∨ (m = .oscillatory ∧ Visits p) ∨
    (Tendsto p atTop atTop ∧ UnboundedTrace M p m)

end Inertia
end Space.Tidal.LongRange
end ThreeBody

end
end

/-! ## A final motion depends only on the tail of the size record -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Tidal.LongRange.Inertia

variable {M : Masses} {p q : ℝ → ℝ} {m : Mode}

lemma Reading.tail (a : Reading M p m) (h : p =ᶠ[atTop] q) : Reading M q m := by
  rcases a with ⟨rfl,b,e⟩ | ⟨rfl,b,e⟩ | ⟨large,a⟩
  · exact .inl ⟨rfl,b,(h.and e).mono fun _ v => v.1 ▸ v.2⟩
  · obtain ⟨B,hB⟩ := eventually_atTop.mp h
    refine .inr (.inl ⟨rfl,b,?_⟩)
    intro R T
    obtain ⟨s,hs,t,ht,x,y⟩ := e R (max T B)
    obtain ⟨u,v⟩ := max_lt_iff.mp hs
    exact ⟨s,u,t,ht,(hB s v.le) ▸ x,(hB t (v.trans ht).le) ▸ y⟩
  refine .inr (.inr ⟨large.congr' h,?_⟩)
  have log {a b} (r : Logarithmic p a b) : Logarithmic q a b := by
    unfold Logarithmic at *
    exact r.congr' (h.mono fun t e => by rw [e])
  have frac {a b} (r : Fractional p a b) : Fractional q a b := by
    unfold Fractional at *
    exact r.congr' (h.mono fun t e => by rw [e])
  cases a with
  | fast v =>
    obtain ⟨x,hx,y,hy,r,z⟩ := v
    exact .fast ⟨x,hx,y,hy,log r,z⟩
  | slow v =>
    obtain ⟨x,hx,r⟩ := v
    exact .slow ⟨x,hx,frac r⟩
  | bound l v =>
    obtain ⟨x,hx,y,hy,r,z⟩ := v
    exact .bound l ⟨x,hx,y,hy,log r,z⟩
  | mixed l v =>
    obtain ⟨x,hx,r⟩ := v
    exact .mixed l ⟨x,hx,frac r⟩
  | drift l v => exact .drift l (frac v)

theorem reading_tail_iff (h : p =ᶠ[atTop] q) :
    Reading M p m ↔ Reading M q m :=
  ⟨fun x => x.tail h,fun x => x.tail h.symm⟩

end ThreeBody.Space.Tidal.LongRange.Inertia
end
end
