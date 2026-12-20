module

public import VelocityTriangle.Resonance

@[expose] public section
noncomputable section
namespace VelocityTriangle
open Set Filter Topology Outbound ParabolicEscape
open scoped NNReal ContDiff Matrix
open Metric
variable {K a b c s t : ℝ} {x y D U A B C Y W L : Chart} {F : Chart → Chart}
  {h:ℝ→Chart} {G:ℝ→Chart→Chart}

def place (U A B C L Y:Chart) (h:ℝ→Chart) (t:ℝ) :=
  orbit U A B Y h t + extra C L (age t)
def speed (U A C L Y:Chart) (G:ℝ→Chart→Chart) (h:ℝ→Chart) (t:ℝ) :=
  flight U A Y G h t + rate C L (age t)

lemma placed (p:0<t) : age t^6 • place U A B C L Y h t =
    projected U A B C L Y (age t) (h (age t)) := by
  rw [place,smul_add,scaled p,projected]
  unfold point shift
  module

lemma Profile.radius (g:Profile K D U A B F) (p:0<t) :
    age t^4 * place U A B C L (F U) h t 0 =
      base K C L (age t)+age t^7*h (age t) 0 := by
  simp only [place,orbit,leftover,base,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
    g.straight,g.first,g.zero,g.tide]
  linear_combination K * age_times p

lemma Profile.outflow (g:Profile K D U A B F) (p:0<t) :
    age t^12 • F U + age t^14 • W +
      age t^15 • residual F U A B C L (F U) W (age t) (h (age t)) =
      F (place U A B C L (F U) h t) := by
  have z:=age_pos p
  rw [residual,←placed p,g.scale _ (by positivity),smul_smul,
     show age t^15*(age t^3)⁻¹=age t^12 by field_simp,
     smul_sub,smul_sub,smul_smul,←pow_mul,mul_inv_cancel₀ (by positivity),one_smul]
  module

lemma place_deriv (c:Control G a) (b:UnitPath h) (e:∀ s∈Icc 0 a,h s=update G h s)
    (p:0<t) (i:age t∈Ioo 0 a) :
    HasDerivAt (place U A B C L Y h) (speed U A C L Y G h t) t :=
  (orbit_deriv c b e p i).add (extra_deriv C L p)

lemma speed_deriv (c:Control G a) (b:UnitPath h)
    (p:0<t) (i:age t∈Ioo 0 a) :
    HasDerivAt (speed U A C L Y G h)
      ((-2/9*age t^8) • A + age t^12 • Y + age t^15 • G (age t) (h (age t)) +
      age t^14 • bend C L (age t)) t :=
  (flight_deriv c b p i).add (rate_deriv C L p)

end VelocityTriangle
