import ScaleRayBudget

/-! The quadratic test is exactly the common energy constraint, even for zero angular momentum. -/
namespace Three.ScaleRay
noncomputable section
open RealPhase Filter Topology RealPhase.Data Set
namespace Path
variable (R : Path) {m : Data} {p w : Snapshot} {x s y t : ℝ}


theorem energy_iff (a : 0 < x) (b : 0 < y) (w : Snapshot) (m : Data)
    (p : Snapshot) (s t : ℝ) :
    m.energy (R.atScale x s w y t).1 (R.atScale x s w y t).2 =
      m.energy (R.launch p x).1 (R.launch p x).2 ↔
    m.kinetic (radial t w.1 (R.marked s w)) = R.budget m p w x y := by
  have d := R.hd x a
  have v := R.hv x a
  simp only [Data.energy,atScale,launch,kin,pot m (mul_pos d b),pot m d,marked,budget]
  field_simp
  constructor <;> intro e <;> linear_combination e

theorem room_iff (h : w.1.apart) (m : Data) (p : Snapshot) (x y s t : ℝ) :
    m.kinetic (radial t w.1 (R.marked s w)) = R.budget m p w x y ↔
    t^2 = R.slope m s w x y * t + R.room m p s w x y := by
  have d := kin_apart m h
  rw [kin_add,slope,room]
  field_simp
  constructor <;> intro e <;> linear_combination e

theorem room_zero (hs : 0 < s) (k : w ∈ R.level p s m) :
    R.room m p s w s (R.d s)⁻¹ = 0 := by
  have h := (R.room_iff k.1.1 m p s (R.d s)⁻¹ s 0).mp <|
    (R.energy_iff hs (inv_pos.mpr (R.hd s hs)) w m p s 0).mp
      (by rw [R.target hs w]; exact k.2.1)
  simpa using h.symm

theorem fits (hs : 0 < s) (k : w ∈ R.level p s m) (a : 0 < x) (b : 0 < y)
    (h : t^2 = R.slope m s w x y * t + R.room m p s w x y) :
    R.atScale x s w y t ∈ R.level p x m := by
  refine ⟨R.target_valid k.1 a b s t,(R.energy_iff a b w m p s t).mpr
    ((R.room_iff k.1.1 m p x y s t).mpr h),?_⟩
  have u := (R.hd s hs).ne'
  have v := (R.hv s hs).ne'
  have e : m.angular w.1 w.2 = (R.d s*R.v s) • m.angular p.1 p.2 :=
    k.2.2.trans (ang m _ _ _ _)
  have l : m.angular w.1 (R.marked s w) = m.angular p.1 p.2 := by
    unfold marked
    calc
      _ = (R.d s*R.v s)⁻¹ • m.angular w.1 w.2 := by
        simpa using ang m 1 (R.d s*R.v s)⁻¹ w.1 w.2
      _ = _ := by rw [e,inv_smul_smul₀ (mul_ne_zero u v)]
  change m.angular (times3 (R.d x*y) w.1)
    (times3 (R.v x/y) (radial t w.1 (R.marked s w))) =
    m.angular (times3 (R.d x) p.1) (times3 (R.v x) p.2)
  rw [ang,ang,ang_add,l,show R.d x*y*(R.v x/y)=R.d x*R.v x by field_simp]

end Path

end
end Three.ScaleRay
