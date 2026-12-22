import SweepPlane

/-! At a lineup, two independent velocity variations that preserve
angular momentum change the derivative of the area. -/
namespace Three.RealPhase.Data.Line
noncomputable section
open Restriction Symmetry
variable (m : Data) {S : Set Snapshot} {r : Snapshot} {ℓ : V ℝ}

def push (i : Fin 3) := m.impulse (arm Xcol Ycol (unit i)) (leg Xcol (unit i))
lemma law (i) : Law (push m i) := m.impulse_law _ _
lemma constant (i) (x y) (k) :
    m.impulse x y (push m i (m.errL ℓ k))=0 :=
  second_L (arm_fixed (fixed_unit _)) (leg_fixed (fixed_unit _)) _ _ _
lemma diag (i : Fin 3) : push m i (m.derivative (normalXY i))=0 := by
  have e : push m i (m.derivative (normalXY i))=
      swing m.c11 m.c12 m.c22 Xcol Ycol (unit i) i :=
    congrFun (normal_step m (unit i)) i
  rw [e]
  fin_cases i <;> simp [swing,arm,leg,cross,unit]

lemma turn (a : m.Valid r) (z : area r=0) (i j : Fin 3)
    (n : ((observe (relative r) ∘ Xcol) ×₃ unit i) j≠0) :
    observe (relative r) (push m i (m.derivative (normalXY j)))≠0 := by
  let φ := observe (relative r)
  have l : (φ ∘ Xcol) ×₃ (φ ∘ Ycol)=0 := by rw [←map_cross];exact (read_area a).trans z
  have o : φ ∘ Xcol≠0 := by
    intro w
    have g := x_sq_unit.map φ
    rw [map_dot,w,zero_dot] at g
    exact g.ne_zero rfl
  have u : φ ∘ (unit i : V Phase)=unit i := by
    funext b
    simp [unit,apply_ite φ]
  change (φ ∘ (push m i ∘ (m.derivative ∘ normalXY))) j≠0
  rw [push,normal_step]
  have d := swing_eval m Xcol Ycol (unit i) a
  change φ ∘ _=swing _ _ _ (φ ∘ Xcol) (φ ∘ Ycol) (φ ∘ unit i) at d
  rw [d,u]
  obtain ⟨t,y⟩ := tilt_real o l
  rw [y,swing_line,Pi.smul_apply,smul_eq_mul]
  apply mul_ne_zero _ n
  apply neg_ne_zero.mpr
  apply mul_ne_zero (norm_positive o).ne'
  have g := inv_pos.mpr m.h₁
  have k := inv_pos.mpr m.h₂
  have w := inv_pos.mpr m.h₃
  unfold α β γ
  apply ne_of_gt
  nlinarith [mul_nonneg g.le (_root_.sq_nonneg t),mul_nonneg k.le (_root_.sq_nonneg (t+1))]

lemma active (a : m.Valid r) (z : area r=0) (k : r∈S) :
    ∃ i j, push m i (m.derivative (normalXY j))∉equationsOf S ∧
      push m j (m.derivative (normalXY i))∉equationsOf S := by
  let φ := observe (relative r)
  let x := φ ∘ Xcol
  have g := x_sq_unit.map φ
  rw [map_dot] at g
  have t : ∃ i j, (x ×₃ unit i) j≠0 := by
    by_contra! b
    apply g.ne_zero
    have v : x=0 := by
      funext i
      fin_cases i
      · simpa [cross,unit] using b 1 2
      · simpa [cross,unit] using b 2 0
      · simpa [cross,unit] using b 0 1
    change x ⋆₃ x=0
    rw [v,zero_dot]
  obtain ⟨i,j,b⟩ := t
  have y : (x ×₃ unit j) i≠0 := by
    have w : (x ×₃ unit j) i= -(x ×₃ unit i) j := by
      rw [←dot_unit (x ×₃ unit j),←dot_unit (x ×₃ unit i),cycle_dot,cycle_dot x (unit i),
        cross_flip (unit j)]
      simp only [dot3,Pi.neg_apply];ring
    rw [w];exact neg_ne_zero.mpr b
  exact ⟨i,j,fun w => turn m a z i j b (w _ (Set.mem_image_of_mem _ k)),
    fun w => turn m a z j i y (w _ (Set.mem_image_of_mem _ k))⟩
end
end Three.RealPhase.Data.Line
