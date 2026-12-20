import PoleFlatVisible

/-! Testing the polynomial clock relation at a planar point needs only the unrestricted tangent there. -/
namespace Three.PoleFlat
noncomputable section
open Filter Topology PoleClock PoleEllipse PoleChart
open RealPhase PoleChart.Site
variable {p : Site} {w : Space} {d : ℕ} {f g : Phase} {F G : Space → ℝ} {l : V ℝ}

lemma cross_value (a : Plane l w.2) (j : l ×₃ p.L = 0) (k : p.Legal w) (h : step p.m f g ∈ equationsOf (PlaneGap.slice p.m p.h p.L l)) :
    observe (p.phase w) g * observe (p.phase w) (p.m.derivative f) -
    observe (p.phase w) f * observe (p.phase w) (p.m.derivative g) =
    (observe (p.phase w) g)^2 := by
  have e : observe (p.phase w) (step p.m f g) = 0 := h _ ⟨p.hit w,a.inside j k,p.relative w⟩
  rw [step,map_sub,map_sub,map_mul,map_mul,map_pow] at e
  exact sub_eq_zero.mp e

lemma rate (a : Plane l w.2) (o : l ×₃ p.L = 0) (k : p.Legal w)
    (q : ∀ y, p.Legal y → F y = y.1^d * observe (p.phase y) f ∧
      G y = y.1^d * observe (p.phase y) g)
    (u : DifferentiableAt ℝ (fun z => F z/G z) w) (j : G w ≠ 0)
    (h : step p.m f g ∈ equationsOf (PlaneGap.slice p.m p.h p.L l)) :
    p.field.act (fun z => F z/G z) w = 1 := by
  obtain ⟨c⟩ := k.passage
  have e : observe (p.phase w) g ≠ 0 := by
    intro r
    exact j (by rw [(q w k).2,r,mul_zero])
  have v := (c.measure f).div (c.measure g) (by rw [c.home];exact e)
  rw [c.home,mul_comm _ (observe (p.phase w) g),cross_value a o k h,div_self (pow_ne_zero _ e)] at v
  have t : HasDerivAt (fun y => F (c.path y)/G (c.path y)) 1 0 := by
    apply v.congr_of_eventuallyEq
    filter_upwards [c.good] with y a
    rw [(q _ a).1,(q _ a).2,mul_div_mul_left _ _ (pow_ne_zero _ a.sign.ne')]
    rfl
  have u' : DifferentiableAt ℝ (fun z => F z/G z) (c.path 0) := by rw [c.home];exact u
  have r := (u'.hasFDerivAt.comp_hasDerivAt (0:ℝ) c.derivative).unique t
  rw [c.home] at r
  exact r

end
end Three.PoleFlat
