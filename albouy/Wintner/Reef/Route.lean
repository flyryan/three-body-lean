module

public import Reef.Slide

@[expose] public section
noncomputable section
namespace Reef
open Set Filter Topology Polynomial
open Foam
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))

/-- A local differential interpretation along a chosen short ray,
with prescribed freedom to change a radical residue. -/
structure Route (b : ℂ) (z : ps) (R : Graph) : Prop extends Tape b R where
  stack : ∀ f, Stack f → ∃ a, R f a ∧ Static a
  slide : ∀ f c, Pulse z f c → ∃ a, R f a ∧ Drift c a
  integral : ∀ {f}, Dom R (δ f) → Dom R f
  pull : ∀ {f}, Dom R (px*f) → Dom R f

variable {b : ℂ} {z f g : ps} {R : Graph} {a y : TT}

theorem route (b : ℂ) (h : Atom z) (n : z≠0) : ∃ R, Route b z R := by
  obtain ⟨A,t,s,l,c⟩ := translate b h n
  obtain ⟨R,j,k,_,m⟩ := t.max (fun _ _ => True) (fun _ _ _ => trivial)
  refine ⟨R,k,?_,?_,?_,?_⟩
  · intro f i
    obtain ⟨a,u,v⟩ := l _ i
    exact ⟨_,j _ _ u,v⟩
  · intro f r i
    obtain ⟨a,u⟩ := c _ _ i
    exact ⟨_,j _ _ u,s _ _ u _ i⟩
  · intro f w
    by_contra o
    obtain ⟨a,u⟩ := w
    obtain ⟨y,q⟩ := k.anti u
    exact o ⟨_,m _ (Extend.tape k ⟨⟨_,u⟩,o⟩ u q)
      (fun _ _ _ => trivial) (Extend.le _ _ _) _ _ (Extend.elt k _ _)⟩
  · exact fun v => (Sat.lift k v).mono (m _ (Sat.tape k) (fun _ _ _ => trivial) (Sat.le k))

namespace Route
variable (d : Route b z R)
include d

lemma root (h : R f a) (j : Stack f) : Static a := by
  obtain ⟨_,p,q⟩ := d.stack f j
  exact q.swap (d.unique p h)

lemma swing {r : ℝ} (h : R f a) (j : Pulse z f r) : Drift r a := by
  obtain ⟨_,p,q⟩ := d.slide f r j
  exact q.swap (d.unique h p)

lemma pop (n : ℕ) (h : Dom R (px^n*f)) : Dom R f := by
  induction n with
  | zero => rwa [pow_zero,one_mul] at h
  | succ n ih =>
    rw [pow_succ',mul_assoc] at h
    exact ih (d.pull h)

lemma solve (n : ℕ) (h : Dom R (((n:ps)*f)+tick f)) : Dom R f := by
  apply d.pop n
  apply d.integral
  apply d.pull
  have u := d.times ⟨_,d.pow d.ind n⟩ h
  change Dom R (tick _)
  rw [tick_mul,tick_monomial,map_natCast]
  convert u using 1
  ring

end Route

end Reef
