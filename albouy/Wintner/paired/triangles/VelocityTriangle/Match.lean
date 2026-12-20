module

public import VelocityTriangle.Return

@[expose] public section
noncomputable section
namespace VelocityTriangle
open Set Filter Topology Outbound ParabolicEscape
open scoped NNReal ContDiff Matrix
open Metric
variable {K a b c s t : ℝ} {x y D U A B C Y W L : Chart} {F : Chart → Chart}
  {h:ℝ→Chart} {G:ℝ→Chart→Chart}

lemma Profile.force (g:Profile K D U A B F)
    (e:bend C L (age t) = W + (-2/K^3 * delay C L (age t) 0) • D)
    (b:UnitPath h) (p:0<t) (r:Radius K (base K C L (age t)) (age t)) :
    0<place U A B C L (F U) h t 0 ∧
    (-2/9*age t^8) • A + age t^12 • F U +
      age t^15 • driving K D F U A B C L W (age t) (h (age t)) +
      age t^14 • bend C L (age t) =
      ((place U A B C L (F U) h t 0)^2)⁻¹ • D + F (place U A B C L (F U) h t) := by
  have v:=g.radius (C:=C) (L:=L) (h:=h) p
  have q:=age_pos p
  have w:0<base K C L (age t)+age t^7*h (age t) 0:=(r.close g.pos (b.2 _)).2.2
  have k:0<place U A B C L (F U) h t 0:=
    pos_of_mul_pos_right (v.symm ▸ w) (by positivity : 0≤age t^4)
  have o:=split_gravity g.pos r (b.2 (age t)) g.lead
  rw [←v,show age t^8/(age t^4*place U A B C L (F U) h t 0)^2 =
    ((place U A B C L (F U) h t 0)^2)⁻¹ by field_simp] at o
  refine ⟨k,?_⟩
  rw [e,←o,←g.outflow (W:=W) p,driving,remnant]
  module

lemma Profile.gap_limit (g:Profile K D U A B F) (b:UnitPath h) :
    Tendsto (fun t=>age t^4 * place U A B C L (F U) h t 0) atTop (𝓝 K) := by
  have d := (age_limit.pow 7).mul ((((continuous_apply 0).comp b.1).continuousAt
    (x:=0)).tendsto.comp age_limit)
  have u:=(((base_cont K C L).continuousAt (x:=0)).tendsto.comp age_limit).add d
  simp only [zero_pow (by decide : (7:ℕ)≠0),zero_mul,add_zero,base_zero] at u
  exact u.congr' <| (eventually_gt_atTop 0).mono fun _ p=>(g.radius p).symm

lemma upper_limit (b:UnitPath h) :
    Tendsto (fun t=> t⁻¹ • place U A B C L Y h t) atTop (𝓝 U) := by
  have z := ((projected_cont U A B C L Y b.1).continuousAt (x:=0)).tendsto.comp age_limit
  rw [scaled_zero] at z
  refine z.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t p
  rw [←age_six p,placed p];rfl

lemma velocity_limit (c:Control G a) (b:UnitPath h) :
    Tendsto (speed U A C L Y G h) atTop (𝓝 U) := by
  have d:= (flight_limit (U:=U) (A:=A) (Y:=Y) c b).add
    (((rate_cont C L).continuousAt (x:=0)).tendsto.comp age_limit)
  rw [rate_zero,add_zero] at d
  exact d

lemma height_limit (b:UnitPath h) (i:U 4=0) (j:A 4=0) (k:Y 4=0) :
    Tendsto (fun t=>place U A B C L Y h t 4) atTop (𝓝 (B 4)) := by
  have d:=(last_limit (B:=B) b i j k).add
    ((continuous_apply 4).continuousAt.tendsto.comp
      (((extra_cont C L).continuousAt (x:=0)).tendsto.comp age_limit))
  simp only [extra_zero,Pi.zero_apply,add_zero] at d
  exact d

end VelocityTriangle
