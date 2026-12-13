module

public import ThreeBody.SpatialLifetime
public import ThreeBody.SpaceContactLift

/-! # The trajectory and its clock do not depend on the choices of the three roots -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

def turnPath (g : Turns) (z : ℝ → Phase) (s : ℝ) := rotate g (z s)

lemma Run.turned (H : Run M e z) (g : Turns) : Run M e (turnPath g z) := by
  refine ⟨fun t => ⟨?_,?_⟩,fun t => (H.valid t).rotate g⟩
  · rw [turnPath,R_rotate]; exact (H.full t).1
  have h := (rotate g).hasFDerivAt.comp_hasDerivAt t (H.full t).2
  rw [←flow_rotate] at h
  exact h

structure Match (M : Masses) (e : ℝ) (z w : ℝ → Phase) : Prop where
  time : clock M e z = clock M e w
  positions : ∀ s, pos M (z s) = pos M (w s)
  velocities : ∀ s, vel M (z s) = vel M (w s)

namespace Match
variable (h : Match M e z w)
include h

lemma domain : lifetime M e z = lifetime M e w := by rw [lifetime,lifetime,h.time]
lemma parameter : inverse M e z = inverse M e w := by rw [inverse,inverse,h.time]
lemma relative : orbit M e z = orbit M e w := by
  funext t
  by_cases ht : t ∈ lifetime M e z
  · rw [inside ht,inside (show t ∈ lifetime M e w by rwa [←h.domain]),place,place,
      h.parameter,h.positions]
  have ht' : t ∉ lifetime M e w := by rwa [←h.domain]
  rw [orbit,ite_eq_right ht,orbit,ite_eq_right ht']

lemma rate : speed M e z = speed M e w := by
  funext t
  rw [speed,speed,h.parameter,h.velocities]

end Match

theorem Run.related (H : Run M e z) (I : Run M e w)
    (h : ∃ g : Turns, rotate g (z 0) = w 0) : Match M e z w := by
  obtain ⟨g,hg⟩ := h
  have hw : turnPath g z = w := (H.turned g).full.unique I.full hg
  subst w
  refine ⟨?_,fun s => (pos_rotate _ _ _).symm,fun s => (vel_rotate _ _ _).symm⟩
  funext t
  simp only [clock,turnPath,tick_rotate]

theorem Run.determined (H : Run M e z) (I : Run M e w) (hc : Clear z 0)
    (hx : pos M (z 0) = pos M (w 0)) (hv : vel M (z 0) = vel M (w 0)) :
    Match M e z w :=
  H.related I ((H.valid 0).turns (I.valid 0) hc hx hv)

structure Start (M : Masses) (X V : Bodies E) (z : ℝ → Phase) : Prop where
  motion : Run M (M.energyOf X V) z
  regular : Clear z 0
  positions : pos M (z 0) = centered M X
  velocities : vel M (z 0) = centered M V

theorem start (M : Masses) (X V : Bodies E) (h : Sundman.ordinary X) :
    ∃ z, Start M X V z := by
  obtain ⟨p,hp,hr,hv,hx,hw⟩ := lift M X V h
  obtain ⟨z,⟨hz,H⟩,_⟩ := unique_run hr hp
  exact ⟨z,H,by rw [Clear,hz]; exact hv,by rw [hz,hx],by rw [hz,hw]⟩

theorem Start.independent {X V : Bodies E} (H : Start M X V z) (I : Start M X V w) :
    Match M (M.energyOf X V) z w :=
  H.motion.determined I.motion H.regular (H.positions.trans I.positions.symm)
    (H.velocities.trans I.velocities.symm)

end ThreeBody.Space
