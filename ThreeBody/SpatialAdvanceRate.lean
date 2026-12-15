module

public import ThreeBody.SpatialAdvanceField

/-! # A joint system for the energy, phase, and physical clock -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space
open ThreeBody.Release
variable {M : Masses} {z w : ℝ → Phase} {p q : Phase} {T S t s r a b c d e k u : ℝ}

namespace Advance
attribute [local fun_prop] ContDiffAt.inner
variable {x : State}

lemma loss (M : Masses) (hx : 0 < R x.2.1) :
    ContDiffAt ℝ 1 (fun y : State => leak M y.1 y.2.1) x := by
  have hh := vector M hx
  refine ContDiffAt.div ?_ (((R_smooth _).comp x phase).pow 2) (pow_ne_zero _ hx.ne')
  unfold rateR
  fun_prop

lemma scale (M : Masses) (hx : 0 < R x.2.1) :
    ContDiffAt ℝ 1 (fun y : State => β M y.1 y.2.1) x := by
  refine ContDiffAt.inv ?_ (weight_pos M x.1 x.2.1).ne'
  have ha := (sizeSq_smooth _).comp x (vector M hx)
  exact ((contDiffAt_const.add ha).add ((loss M hx).pow 2)).add
    (((vol_smooth _).comp x phase).pow 2)

/-- Carry a constant energy, the spatial phase, and the physical clock
in one system. Only the simultaneous collision has been removed. -/
def augmented (M : Masses) (x : State) : State :=
  (0,flow M x.1 x.2.1,tick M x.1 x.2.1)

lemma smooth (M : Masses) (hx : 0 < R x.2.1) : ContDiffAt ℝ 1 (augmented M) x := by
  have h := scale M hx
  exact contDiffAt_const.prodMk ((h.smul (vector M hx)).prodMk
    (h.mul ((vol_smooth _).comp x phase)))

def domain : Set State := {x | 0 < R x.2.1}

lemma domain_open : IsOpen domain :=
  isOpen_lt continuous_const (R_continuous.comp continuous_snd.fst)

end Advance

end ThreeBody.Space
