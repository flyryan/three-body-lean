module

public import ThreeBody.SpatialKeplerRecovery

/-! # Following the limiting orbit at the same physical time -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

variable {D : Set ℝ} {Q V : Triple3} {f g u₁ u₂ : ℝ → Triple3} {x y : E}

namespace Tidal.Scattering
open Burrau
variable {P Z : Triple3} {B C U W : E} {j L v R : ℝ} {n i : ℕ}

variable {l : Ellipse} {K : ℝ}

theorem Aligned.spatial_motion (h : Aligned M f K l) (a : Departure M f) :
    Tracks 2 (innerPos f) (l.position (gm M) K) ∧
    Tracks 2 (innerVel f) (l.velocity (gm M) K) := by
  obtain ⟨hu,hv,hp,hq⟩ := h.project
  obtain ⟨u,v,p,q⟩ := a.bounded
  have hd := (Tracks.refl 2 (fun _ => (1:ℝ))).sub hq
  have db := (fixed (1:ℝ)).sub q
  have ub := hu.bound_right u
  have vb := hv.bound_right v
  have hs := (hd.smul hu db ub).add (hp.smul hv p vb)
  have hi := hd.reciprocal (by decide) l.floor_pos
    (Eventually.of_forall fun _ => l.below _)
  have iv := hi.symm.bound_right (reciprocal l.floor_pos
    (Eventually.of_forall fun _ => l.below _))
  have hx := hi.smul hv iv vb
  have hk := h.speed.weaken (i:=2) (by decide)
  have hr := hk.ratio (by decide) h.pace (gm M)
  have hsb := (db.smul u).add (p.smul v)
  have hrb := hr.symm.bound_right (fixed (gm M/K^2))
  constructor
  · refine (hr.smul hs hrb (hs.bound_right hsb)).congr ?_
      (Eventually.of_forall fun _ => rfl)
    exact a.states.mono fun _ ht => ht.recover.1
  refine (hk.smul hx a.scales.1 (hx.bound_right (iv.smul v))).congr ?_
    (Eventually.of_forall fun _ => rfl)
  exact a.states.mono fun _ ht => ht.recover.2

end Tidal.Scattering

end ThreeBody.Space
