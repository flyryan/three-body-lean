module

public import ThreeBody.SpatialWeighRational

/-! # The rational formula agrees with every physical release fitting the data -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Weighing

open ThreeBody.Release hiding distances
open Sides
variable {M N : Masses} {P V Q W : Triple3} {D F : Set ℝ} {f g : ℝ → Triple3}


namespace Rational
variable {r α : Data}

lemma lift_read (hr : valid r) (w : Data) :
    lift (read r w) = decode (lift r) (lift w) := by
  obtain ⟨ha,hb,hc,_⟩ := hr
  exact Prod.ext (one_eq hb hc ha) (Prod.ext (one_eq hc ha hb) (one_eq ha hb hc))

def adjusted (r α : Data) : Data := (r.1*α.1,r.2.1*α.2.1,r.2.2*α.2.2)

theorem exact_formula (hr : valid r) (α : Data) :
    lift (read r (adjusted r α)) = release (lift r) (lift α) := by
  rw [lift_read hr,release]
  simp only [adjusted,lift,Rat.cast_mul]

lemma geometry (hr : valid r) (hp : distances P = lift r) :
    Strict P ∧ ¬Equilateral P := by
  obtain ⟨ha,hb,hc,ha',hb',hc',hn⟩ := hr
  change (‖a P‖,‖b P‖,‖c P‖) = ((r.1:ℝ),(r.2.1:ℝ),(r.2.2:ℝ)) at hp
  simp only [Prod.mk.injEq] at hp
  have he : Equilateral P ↔ ‖a P‖=‖b P‖ ∧ ‖b P‖=‖c P‖ :=
    and_congr (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _))
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _))
  rw [he,Strict,hp.1,hp.2.1,hp.2.2]
  exact_mod_cast And.intro (And.intro ha' (And.intro hb' hc')) hn

theorem correct (H : MaximalFlight M P 0 D f) (hr : valid r)
    (hp : distances P = lift r) (hα : Acceleration f = lift α) :
    Option.map lift (weigh r α) = some (Parameters M) := by
  obtain ⟨hs,hn⟩ := geometry hr hp
  rw [weigh,ite_eq_left hr,Option.map_some]
  change some (lift (read r (adjusted r α))) = _
  rw [exact_formula hr,←hp,←hα,six_formula H hs hn]

end Rational

end ThreeBody.Space.Weighing
