import PlaneReadFinal

/-! An explicit continuous branch of the radial quadratic. -/
namespace Three.PlanePath
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap PlaneRead Filter Topology
variable {m : Data} {h a b : ℝ} {ℓ n x y : V ℝ} {A : Axes n} {w : Coord} {r : Snapshot}


def plusRoot (a b c : ℝ) := (Real.sqrt (b^2 + 2*a*c)-b)/a

lemma greater {c : ℝ} (u : 0 < a) (v : 0 < c) :
    0 < plusRoot a b c ∧ a*plusRoot a b c+b > 0 ∧
      a*(plusRoot a b c)^2/2+b*plusRoot a b c = c := by
  let s := Real.sqrt (b^2+2*a*c)
  have hs : s^2 = b^2+2*a*c := Real.sq_sqrt (by positivity)
  have nn : 0 ≤ s := Real.sqrt_nonneg _
  have sa : b < s := by nlinarith [mul_pos u v]
  have sp : 0 < s := by nlinarith [mul_pos u v,_root_.sq_nonneg b]
  have atb : a*plusRoot a b c+b = s := by
    rw [plusRoot,mul_div_cancel₀ _ u.ne',sub_add_cancel]
  refine ⟨div_pos (sub_pos.mpr sa) u,by rwa [atb],?_⟩
  rw [←atb] at hs
  apply mul_left_cancel₀ (show 2*a ≠ 0 by positivity)
  linear_combination hs

def offset (m : Data) (p q y : V ℝ) (target : ℝ) :=
  plusRoot ((m.m₂⁻¹+m.m₃⁻¹)*(y ⋆₃ y)) (m.secondV p q ⋆₃ y) (target-m.cost p q)

theorem root (m : Data) {p q : V ℝ} {target : ℝ} (e : y ≠ 0) (l : m.cost p q < target) :
    let t := offset m p q y target
    0 < t ∧ m.cost p (q+t • y) = target ∧ 0 < m.secondV p (q+t • y) ⋆₃ y := by
  have d := mul_pos (add_pos (inv_pos.mpr m.h₂) (inv_pos.mpr m.h₃)) (norm_positive e)
  have k := greater (b:=m.secondV p q ⋆₃ y) d (sub_pos.mpr l)
  dsimp only [offset]
  exact ⟨k.1,by rw [m.radial_cost,k.2.2,add_sub_cancel],by rw [m.radial_change];exact k.2.1⟩

end
end Three.PlanePath
