module

public import VelocityTriangle.Sight

@[expose] public section
noncomputable section
namespace VelocityTriangle
open Set Filter Topology Outbound ParabolicEscape
open scoped NNReal ContDiff Matrix
open Metric
variable {K a b c s t : ℝ} {x y D U A B C Y W L : Chart} {F : Chart → Chart}
  {h:ℝ→Chart} {G:ℝ→Chart→Chart}
open Tilt
variable {d f n u v w g : V ℝ} {ι:Type} {q p : ℝ→Four.Row ι ℝ} {M:ι→ℝ} {I:Set ℝ}

namespace Facing

variable {d r:ℝ}

theorem reflect (p:0<a) (q:0<c) (x:0<d) (y:0<r) :
    ∃ (T:ℝ) (u v:ℝ→Chart),
      Future ![a,a,c,c] T (fun t=>points (c/(a+c)) (u t)) (fun t=>points (c/(a+c)) (v t))
        (points (c/(a+c)) (triangle d r)) ∧
      ∀ t∈Ioi T,0<u t 0 ∧ 0<u t 2 := by
  obtain ⟨u,v,h⟩:=layout p c x y
  have h₂:∀ᶠ t in atTop, 0<u t 2 := by
    have w:=tendsto_pi_nhds.mp h.linear 2
    filter_upwards [eventually_gt_atTop 0,w.eventually (lt_mem_nhds x)] with t i j
    exact pos_of_mul_pos_right j (inv_nonneg.mpr i.le)
  have z:=h.height.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1))
  obtain ⟨T,P⟩:=eventually_atTop.1 <|
    (eventually_gt_atTop (0:ℝ)).and (h.rising.and (z.and (h₂.and (h.speed.and h.accel))))
  have i (t:ℝ) (j:t∈Ioi T) : 0<u t 0 := (P t (le_of_lt j)).2.1
  have k (t:ℝ) (j:t∈Ioi T) : 0<u t 4 := (P t (le_of_lt j)).2.2.1
  have b (t:ℝ) (j:t∈Ioi T) : 0<u t 2 := (P t (le_of_lt j)).2.2.2.1
  let z:=c/(a+c)
  have w:Continuous (points z):=(flatMap z).continuous_of_finiteDimensional
  refine ⟨T,u,v,⟨(P T le_rfl).1,?_,fun t j=>planar (k t j) _,
    seen _ y h.linear (eventually_gt_atTop _) i k,?_,w.continuousAt.tendsto.comp h.slope⟩,fun t j=>⟨i t j,b t j⟩⟩
  · refine ⟨?_,isOpen_Ioi,isPreconnected_Ioi,fun t j=>distinct (i t j) (b t j) (k t j) _,
      fun t j=>points_deriv _ (P t (le_of_lt j)).2.2.2.2.1,?_⟩
    · intro l
      fin_cases l <;> simp <;> assumption
    · intro t j
      rw [forces (i t j) (b t j) p q]
      exact points_deriv _ (P t (le_of_lt j)).2.2.2.2.2
  · exact (w.continuousAt.tendsto.comp h.linear).congr' <|
      Eventually.of_forall fun t=>(flatMap z).map_smul t⁻¹ (u t)

end Facing

end VelocityTriangle
