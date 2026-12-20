import FastTurnFinal

/-! The difference of two equally drifting quotients is stationary after clearing denominators. -/
namespace Three.FastSlide
noncomputable section
open Filter Topology Set PoleClock FastMesh FastRow FastTurn
variable {F G R S A B : ℝ → ℝ} {t c a b : ℝ}

/-- A cleared quotient with a fixed drift. -/
def Rate (F G : ℝ → ℝ) (c t : ℝ) :=
  ∃ u v, HasDerivAt F u t ∧ HasDerivAt G v t ∧ u*G t - F t*v = c * (G t)^2

theorem Rate.subtract (h : Rate F G c t) (k : Rate R S c t) :
    Still (fun x => F x*S x-R x*G x) (fun x => G x*S x) t := by
  obtain ⟨u,v,l,r,m⟩ := h
  obtain ⟨p,q,i,j,n⟩ := k
  refine ⟨_,_,(l.mul j).sub (i.mul r),r.mul j,?_⟩
  linear_combination (S t)^2 * m - (G t)^2 * n

theorem preserve (h : Still F G t) (d : HasDerivAt R a t) :
    Still (fun x => F x*R x) (fun x => G x*R x) t := by
  obtain ⟨u,v,l,r,m⟩ := h
  refine ⟨_,_,l.mul d,r.mul d,?_⟩
  linear_combination (R t)^2 * m

theorem replaceBoth (h : Still F G t) (i : F =ᶠ[𝓝 t] R) (j : G =ᶠ[𝓝 t] S) :
    Still R S t := by
  obtain ⟨u,v,l,r,m⟩ := h
  exact ⟨u,v,l.congr_of_eventuallyEq i.symm,r.congr_of_eventuallyEq j.symm,by
    rw [← i.self_of_nhds,← j.self_of_nhds];exact m⟩

theorem fromAnchor (h : Rate F G c t) (k : Rate R S c t)
    (d : HasDerivAt B b t) :
    Still (fun x => (F x * B x - G x * A x) * (S x * B x) -
      (R x * B x - S x * A x) * (G x * B x))
      (fun x => (G x * B x) * (S x * B x)) t := by
  have u := preserve (h.subtract k) (d.pow 2)
  apply replaceBoth u
  · exact Eventually.of_forall fun _ => by simp only [Pi.pow_apply];ring
  · exact Eventually.of_forall fun _ => by simp only [Pi.pow_apply];ring

end
end Three.FastSlide
