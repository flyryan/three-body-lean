module

public import ThreeBody.SpaceFlyoutWaveRotating

/-! # A square root in the exterior frame and its canonical rate -/
@[expose] public section
noncomputable section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release Burrau
open Tidal Tidal.Shooting
open Tidal.Shooting.Tilt (mass base normal axis initial Chosen)
open Tidal.Ejection (jacobi radialSpeed)
open Tidal.BoundedPair (lengthAt)
open Tidal.RadialPhase (instant)
open scoped ComplexConjugate
namespace Tidal.Shooting.Wave
variable {D : Set ℝ} {Q V P : Triple3} {f : ℝ → Triple3} {α : ℝ → ℝ}
  {s t r e p k a b R h c d : ℝ} {z w m n v : ℂ} {x y : E}
namespace Orbit
variable {o : Orbit}
def seed : ℂ := (2-Complex.I)/↑(√5:ℝ)

lemma seed_sq : seed^2 = (3-4*Complex.I)/5 := by
  rw [seed,div_pow,←Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
  norm_num [sub_sq,Complex.I_sq]
  ring

lemma Outgoing.seed_at (h : o.Outgoing p k) :
    o.X 0 = seed^2 := by
  rw [X,frame,R,h.launch_x,h.launch_y,mul_one]
  have hm : ‖(300 + 400*Complex.I:ℂ)‖ = 500 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
    rw [Complex.sq_norm]
    norm_num [Complex.normSq_apply]
  rw [hm,seed_sq,map_div₀,Complex.conj_ofReal]
  norm_num [map_ofNat]
  ring

def aux (o : Orbit) (q : ℝ → ℂ) (s : ℝ) : ℂ := conj (q s) * o.U s/2

structure Lift (o : Orbit) (q : ℝ → ℂ) (s : ℝ) : Prop extends o.Law s where
  square : q s ^ 2 = o.X s
  flow : HasDerivAt q (o.aux q s - Complex.I*o.omega s*q s/2) s

lemma root_radius (L : o.Law s) (H : z^2 = o.X s) : ‖z‖^2 = o.r s := by
  rw [←norm_pow,H,L.X_norm]

lemma root_prod (L : o.Law s) (H : z^2 = o.X s) : conj z*z = o.r s := by
  rw [Complex.conj_mul',←Complex.ofReal_pow,root_radius L H]

lemma root_rate (L : o.Law s) (H : z^2 = o.X s) :
    ((o.r s:ℂ)*o.U s - Complex.I * o.omega s * o.X s)/(2*o.X s)*z =
      conj z * o.U s/2 - Complex.I*o.omega s*z/2 := by
  have hz : z ≠ 0 := fun h => L.X_nonzero (by simp [←H,h])
  rw [←H,←root_prod L H]
  field_simp

theorem Outgoing.lift (h : o.Outgoing p k) :
    ∃ q, q 0 = seed ∧ ∀ s ≥ 0, o.Lift q s := by
  obtain ⟨q,q₀,hq⟩ := root_exists (fun s hs => (h.law s hs).X_nonzero)
    (fun s hs => (h.law s hs).flow_X) (fun s hs => (h.law s hs).X_velocity_cont)
    h.seed_at.symm
  refine ⟨q,q₀,fun s hs => ⟨h.law s hs,(hq s hs).1,?_⟩⟩
  have hd := (hq s hs).2
  rw [root_rate (h.law s hs) (hq s hs).1] at hd
  exact hd

end Orbit

end Tidal.Shooting.Wave

end ThreeBody.Space
