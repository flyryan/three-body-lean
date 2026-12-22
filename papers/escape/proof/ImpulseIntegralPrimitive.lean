import ImpulseIntegralRadius

/-! A coordinate primitive with opposite signs at the two ends. -/
namespace Three.ImpulseIntegral
noncomputable section
open RealPhase Filter Topology ImpulseGeometry Set MeasureTheory
variable {q v : V ℝ} {σ a r : ℝ}

def primitive (q v : V ℝ) (σ : ℝ) (i : Fin 3) (a : ℝ) :=
  σ * (a / len (z q v σ a) * (v i / (v ⋆₃ v)) -
    (σ+k q v σ*a)/len (z q v σ a) * (normal v q i / (normal v q ⋆₃ normal v q)))

lemma primitive_aux {U W L H t x y : ℝ} (hs : σ^2=1) (h : U ≠ 0) (g : W ≠ 0) :
    σ * (σ*H*W/L^3 * (y/W) - -σ*t*U/L^3 * (x/U)) = L⁻¹^3 * (t*x+H*y) := by
  rw [show σ * (σ*H*W/L^3 * (y/W) - -σ*t*U/L^3 * (x/U)) =
    σ^2 * (H/L^3 * y + t/L^3 * x) by
      by_cases hl : L=0
      · simp [hl]
      field_simp
      ring, hs]
  ring

theorem primitive_deriv (h : v≠0) (b : normal v q≠0) (hs : σ^2=1) (i : Fin 3) (a : ℝ) :
    HasDerivAt (primitive q v σ i) (F (z q v σ a) i) a := by
  have hL := (length_pos_iff _).mpr (z_ne h b hs a)
  have hr := radius h b hs a
  have ha := hasDerivAt_id' a
  have hx := (ha.div hr hL).mul_const (v i / (v ⋆₃ v))
  have hy := ((((ha.const_mul (k q v σ)).const_add σ).div hr hL).mul_const
    (normal v q i / (normal v q ⋆₃ normal v q)))
  obtain ⟨ex,ey⟩ := slope_id (σ:=σ) (K:=k q v σ) hL (radius_sq h q σ a) rfl
  convert! ((hx.sub hy).const_mul σ) using 1
  rw [ex,ey]
  exact (primitive_aux (x:=normal v q i) (y:=v i) (t:=a) (L:=len (z q v σ a))
    (H:=σ+k q v σ*a) hs (self_ne b) (self_ne h)).symm

theorem pulled (h : v≠0) (b : normal v q≠0) (hs : σ^2=1) (i : Fin 3) (r : ℝ) :
    HasDerivAt (fun t => primitive q v σ i (t^2)) (2*r*F (u q v σ r) i) r := by
  have g : HasDerivAt (fun t => t^2) (2*r) r := by
    convert! (hasDerivAt_id' r).pow 2 using 1; norm_num
  convert! (primitive_deriv h b hs i (r^2)).comp r g using 1
  rw [line_eq, mul_comm]

end
end Three.ImpulseIntegral
