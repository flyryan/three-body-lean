import PhasePotentialFinal

/-! A completed square supplies the optimal base length and critical energy. -/
namespace Three.PhaseMinimum
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential 
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ} {J T r₀ : ℝ}


def floorEnergy (T J : ℝ) := -(T^2/(4*J))
def optimal (T J : ℝ) := 2*J/T

lemma opt_pos (p : 0<T) (d : 0<J) : 0<optimal T J :=
  div_pos (mul_pos zero_lt_two d) p

lemma floor_neg (p : 0<T) (d : 0<J) : floorEnergy T J<0 :=
  neg_neg_of_pos (div_pos (pow_pos p 2) (mul_pos (by norm_num) d))

lemma difference (T : ℝ) (h : ℝ) (d : 0<J) (n : 0<r₀) :
    (h+T/r₀)*r₀^2-J =
      (h-floorEnergy T J)*r₀^2-(T*r₀-2*J)^2/(4*J) := by
  unfold floorEnergy
  field_simp
  ring

lemma least (p : 0<T) (d : 0<J) (n : 0<r₀) (u : J≤(h+T/r₀)*r₀^2) :
    floorEnergy T J≤h ∧
    (h=floorEnergy T J → r₀=optimal T J ∧ J=(h+T/r₀)*r₀^2) := by
  have e:=difference T h d n
  have a : 0<4*J:=by positivity
  have b:=div_nonneg (_root_.sq_nonneg (T*r₀-2*J)) a.le
  constructor
  · apply sub_nonneg.mp
    apply (mul_nonneg_iff_left_nonneg_of_pos (pow_pos n 2)).mp
    linarith
  intro g
  rw [g,sub_self,zero_mul] at e
  rw [g] at u
  have y : (T*r₀-2*J)^2/(4*J)=0:=by linarith
  have z:=((div_eq_zero_iff.mp y).resolve_right a.ne')
  have r : T*r₀=2*J:=sub_eq_zero.mp (sq_eq_zero_iff.mp z)
  rw [g]
  exact ⟨(eq_div_iff p.ne').mpr ((mul_comm _ _).trans r),by linarith⟩

end
end Three.PhaseMinimum
