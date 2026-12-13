module

public import ThreeBody.FlyAxis

/-! # The actual planar system has the required reference flight -/
@[expose] public section
noncomputable section
open Set Filter Real ComplexConjugate
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Release.Escape.Lift
variable {T S t r a b c d e k u : ℝ}

open Complex (I)
variable {Y Q h : ℝ}

lemma axial_field (a b Y Q h : ℝ) :
    field (axial a b Y Q h) =
    axial b (h*a - a^5/(2*sep a Y^3)) (a^2*Q) (-3*a^2*Y/sep a Y^3)
      (-(a^3)*b/sep a Y^3) := by
  rw [field,bend,change,(axial_forces a b Y Q h).1,(axial_forces a b Y Q h).2,axial_length]
  simp only [flowBase,root,rate,innerEnergy,speed,axial,Prod.mk.injEq,true_and]
  refine ⟨?_,?_,?_,?_⟩
  · simp [Complex.real_smul]
    ring
  · rw [smul_smul]
  · rw [smul_smul]; congr 1; ring
  rw [real_inner_smul_right]
  simp [Complex.inner]
  ring

lemma axial_rate {a b Y Q h : ℝ → ℝ} (R : Reference a b Y Q h T) (ht : t ∈ Icc 0 T) :
    HasDerivAt (fun s => axial (a s) (b s) (Y s) (Q s) (h s))
      (field (axial (a t) (b t) (Y t) (Q t) (h t))) t := by
  rw [axial_field]
  have hl {f : ℝ → ℝ} {c : ℝ} (hd : HasDerivAt f c t) :
      HasDerivAt (fun s => (f s : ℂ)) (c:ℂ) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hd
  exact (hl (R.da t ht)).prodMk ((hl (R.db t ht)).prodMk (((R.dY t ht).smul_const I).prodMk
    (((R.dQ t ht).smul_const I).prodMk (R.dh t ht))))

theorem nearby_cross {R : ℝ} (hd : 0 < d) (hR : 0 < R) :
    ∀ᶠ p in 𝓝 seed, crosses d R p := by
  obtain ⟨T,hT,a,b,Y,Q,h,G,h₁,h₂,h₃⟩ := reference R hR
  let z t := axial (a t) (b t) (Y t) (Q t) (h t)
  have hz : z 0 = seed := by
    dsimp only [z]
    rw [G.a0,G.b0,G.Y0,G.Q0,G.h0]
    rfl
  have H : Run z T := by
    intro t ht
    refine ⟨?_,axial_rate G ht⟩
    have he := axial_sep (a t) (b t) (Y t) (Q t) (h t)
    exact ⟨(G.pos _ ht).trans_eq he.1.symm,(G.pos _ ht).trans_eq he.2.symm⟩
  have hn (t : ℝ) (ht : t ∈ Icc 0 T) : near d (z t) := axial_near hd (G.pos _ ht)
  have hf : outside R (z T) := by
    refine ⟨?_,?_,?_⟩
    · simpa [height,z,axial,outer,Complex.real_smul] using h₁
    · simpa [drift,z,axial,speed,Complex.real_smul] using
        (show (1:ℝ)/4 < Q T by linarith)
    rw [show z T = axial _ _ _ _ _ from rfl,axial_length]
    linarith
  rw [← hz]
  exact follow H hT hn hf

end ThreeBody.Release.Escape.Lift
