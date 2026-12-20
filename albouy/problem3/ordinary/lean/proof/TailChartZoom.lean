import TailChartSolve

/-! Rescaling the chart preserves the physical path, including at zero. -/
namespace Three.TailChart
noncomputable section
open RealPhase PathForce TailKernel Filter Topology
variable {m : Data} {a b : Point} {k : ℝ} {H : Track}

def scale (H : Track) (s : J) := (s:ℝ) • shrink H s

def translate (m : Data) (k : ℝ) (a b : Point) (s : J) :=
  (s:ℝ)^2 • b + (2*k*((s:ℝ)^2*Real.log s)) • A m a

theorem scale_value (H : Track) (s t : J) :
    view (scale H s) t = (s:ℝ) • view H (s*t) := rfl

theorem state_scale (a : Point) (H : Track) (s t : J) :
    view (state a (scale H s)) t = view (state a H) (s*t) := by
  rw [line,line,scale_value,smul_smul,mul_comm (t:ℝ)]
  rfl

theorem scale_safe (h : Safe (state a H)) (s : J) : Safe (state a (scale H s)) := by
  intro t
  rw [state_scale]
  exact h _

theorem R_zero (m : Data) (a : Point) (e : view H 0=0) :
    view (R m a H) 0=0 := by
  have u (f : Edge) : edgeAt (0:Point) f=0 := by
    funext i
    cases f <;> simp [at_z, at_y, at_x]
  have j (f : Edge) (i : Fin 3) : side H f i 0=0 := by
    rw [side_value,e,u];rfl
  have k (f : Edge) : shiftSq (promote a) H coordR f 0=0 := by
    simp [shiftSq,dot3,j]
  have w (f : Edge) (i : Idx) : shiftFrac (promote a) H coordR f i 0=0 := by
    simp [shiftFrac,shiftCube,shiftInv,radial,k,j]
  funext i
  change together m (shiftFrac (promote a) H coordR) i 0=0
  simp [together,w]

theorem Sol.R_scale (u : Sol m k a b H) (s : J) :
    R m a (scale H s) = scale (R m a H) s := by
  have e (t : J) : view (R m a (scale H s)) t = view (scale (R m a H) s) t := by
    by_cases ht : (t:ℝ)=0
    · have h0 : t=0 := Subtype.ext ht
      subst t
      have v : view (scale H s) 0 = 0 := by rw [scale_value,mul_zero,u.at_zero,smul_zero]
      rw [R_zero m a v,scale_value,mul_zero,R_zero m a u.at_zero,smul_zero]
    have d := PathForce.value m (safe_promote u.away) (scale_safe u.safe s) t
    rw [←view_move, view_promote] at d
    change A m (view (state a (scale H s)) t) =
      A m a + (t:ℝ) • view (R m a (scale H s)) t at d
    rw [state_scale, u.force] at d
    apply smul_right_injective Point ht
    dsimp only
    rw [scale_value, smul_smul, mul_comm (t:ℝ)]
    exact (add_left_cancel d).symm
  funext i
  ext t
  exact congrFun (e t) i

theorem Sol.moment_scale (u : Sol m k a b H) (s : J) :
    M (R m a H) s = (s:ℝ)^2 • M (R m a (scale H s)) 1 := by
  rw [u.R_scale, scale, M_smul, M_zoom, smul_smul, pow_succ]

end
end Three.TailChart
