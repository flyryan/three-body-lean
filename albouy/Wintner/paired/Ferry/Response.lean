module

public import Ferry.Ray

@[expose] public section
noncomputable section
namespace Ferry
open Set Filter Topology Four Tilt Harbor
open scoped Classical Matrix ContDiff
variable {ι : Type} {o i j : ι} {b d t h a c : ℝ}
  {q v : ℝ→Row ι ℝ} {m : ι→ℝ} {I : Set ℝ} {u : Row ι ℝ}
  {x y z w f n g : ℝ→V ℝ} {X Y Z A B C U W N H K L F : V ℝ}
variable {r y₀ y₁ : ℝ→ℝ} {x₀ x₁ x₂ a₀ a₁ a₂ : ℝ→V ℝ}
lemma change {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {P : E→F} {J : E →L[ℝ] F}
    {a v : E} {x y : ℝ→E} (p : HasStrictFDerivAt P J a)
    (l : Tendsto x atTop (𝓝 a)) (k : Tendsto y atTop (𝓝 a))
    (d : Tendsto (fun t=>r t • (x t-y t)) atTop (𝓝 v)) :
    Tendsto (fun t=>r t • (P (x t)-P (y t))) atTop (𝓝 (J v)) := by
  have h:= (Asymptotics.isBigO_refl r atTop).smul_isLittleO
    (p.isLittleO.comp_tendsto (l.prodMk_nhds k))
  have e:=h.norm_right.tendsto_zero_of_tendsto d.norm
  have g:=e.add ((J.continuous.tendsto v).comp d)
  rw [zero_add] at g
  refine g.congr' (Eventually.of_forall fun t=>?_)
  simp only [Function.comp_apply,map_smul]
  rw [smul_sub,sub_add_cancel]

variable [Fintype ι]

def field (m : ι→ℝ) (u : Row ι ℝ) (i : ι) (X : V ℝ) :=
  fderiv ℝ (beyond m u i) (u,u i) (0,X)

lemma linear (a : ℝ) (m : ι→ℝ) (u : Row ι ℝ) (i : ι) (X : V ℝ) :
    field m u i (a • X)=a • field m u i X := by
  unfold field
  rw [←map_smul,Prod.smul_mk,smul_zero]

end Ferry
