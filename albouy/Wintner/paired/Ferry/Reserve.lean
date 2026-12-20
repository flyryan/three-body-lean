module

public import Ferry.Response

@[expose] public section
noncomputable section
namespace Ferry
open Set Filter Topology Four Tilt Harbor
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n g : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
variable {r y₀ y₁ : ℝ→ℝ} {x₀ x₁ x₂ a₀ a₁ a₂ : ℝ→V ℝ}
variable [Fintype ι]

lemma rescaled (m : ι→ℝ) (q : ℝ→Row ι ℝ) (u : Row ι ℝ)
    (i j : ι) (t : ℝ) (h : 0<t) :
    (radius (edge q i j) t^2/t) •
    (beyond m u i (t⁻¹ • q t,t⁻¹ • q t j) - beyond m u i (t⁻¹ • q t,t⁻¹ • q t i)) =
    t • (radius (edge q i j) t^2 • residual m u i j (q t)) := by
  change _ • (remote m u i (t⁻¹ • q t) j - remote m u i (t⁻¹ • q t) i) = _
  rw [remote_scale _ _ _ _ _ h,remote_scale _ _ _ _ _ h,←smul_sub,smul_smul,smul_smul,
    Harbor.residual]
  congr 1
  field_simp

lemma vector (a : Pair u i j) (p : Exterior m I q v u)
    (s : Parabolic (m i+m j) (edge q i j) (edge v i j))
    (d : Tendsto (direction (edge q i j)) atTop (𝓝 Z)) :
    Tendsto (fun t=>t • (radius (edge q i j) t^2 • residual m u i j (q t))) atTop
      (𝓝 (lead (m i+m j)^2 • field m u i Z)) := by
  let L:=lead (m i+m j)
  let r:=radius (edge q i j)
  have h₀:=(beyond_smooth m u i)
  have h := h₀.hasStrictFDerivAt (h₀.differentiableAt one_ne_zero).hasFDerivAt one_ne_zero
  have l : Tendsto (fun t=>t⁻¹ • q t j) atTop (𝓝 (u i)) := by
    rw [←a.same]
    exact tendsto_pi_nhds.mp p.limit j
  have k : Tendsto (fun t=>t⁻¹ • q t i) atTop (𝓝 (u i)) :=
    tendsto_pi_nhds.mp p.limit i
  have e : Tendsto (fun t=>(r t^2/t) • ((t⁻¹ • q t,t⁻¹ • q t j)-(t⁻¹ • q t,t⁻¹ • q t i)))
      atTop (𝓝 ((0:Row ι ℝ),L^2 • Z)) := by
    have g:=((scale_step (a.duo p) s).pow 2).smul d
    refine (tendsto_const_nhds.prodMk_nhds g).congr' ?_
    filter_upwards [(a.duo p).pos,eventually_gt_atTop (0:ℝ)] with t u h
    simp only [Prod.mk_sub_mk,sub_self,Prod.smul_mk,smul_zero,direction,ray,step,div_pow,
      mul_pow,Real.sq_sqrt u.le,←smul_sub,smul_smul,edge]
    congr 2
    unfold r
    field_simp
  have v:=change h (p.limit.prodMk_nhds l) (p.limit.prodMk_nhds k) e
  rw [←linear]
  refine v.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
  exact rescaled m q u i j t ht

end Ferry
