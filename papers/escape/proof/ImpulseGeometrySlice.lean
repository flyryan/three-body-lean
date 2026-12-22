import ImpulseGeometryPlane

/-! An explicit linear slice transverse to the three rotations and the time translation. -/
namespace Three.ImpulseGeometry
noncomputable section
open RealPhase Filter Topology
variable {q v w u a b : V ℝ} {x y : Point} {α β γ : ℝ}
variable {p : State} {i : Fin 8 → ℝ} {A : Point → Point} {e : Edge} {c : Edge → ℝ}

abbrev Input := Fin 8 → ℝ

private def col (i : Input) : V ℝ := ![i 2,i 3,i 4]

private lemma col_add (i j : Input) : col (i+j) = col i+col j := by
  funext t
  fin_cases t <;> rfl

private lemma col_smul (a : ℝ) (i : Input) : col (a • i)=a • col i := by
  funext t
  fin_cases t <;> rfl

private lemma pack_add (a b c d : V ℝ) : pack (a+c) (b+d) = pack a b + pack c d := by
  funext t; cases t <;> rfl

private lemma pack_smul (r : ℝ) (a b : V ℝ) : pack (r • a) (r • b) = r • pack a b := by
  funext t; cases t <;> rfl

/-- Three changes in the velocity Gram matrix and five changes in position.
The first edge has no time-shift direction in this slice. -/
def slice (x : Point) : Input →ₗ[ℝ] State :=
  let v := edgeAt x .x
  let w := edgeAt x .y
  { toFun := fun i => (pack (i 0 • w+i 1 • (v ×₃ w)) (col i),
                        pack (i 5 • v) (i 6 • v + i 7 • w))
    map_add' := by
      intro i j
      simp only [Pi.add_apply,add_smul,col_add,Prod.mk_add_mk]
      rw [add_add_add_comm (i 0 • w),add_add_add_comm (i 6 • v),pack_add,pack_add]
    map_smul' := by
      intro a i
      simp only [Pi.smul_apply,smul_eq_mul,← smul_smul,col_smul,← smul_add,
        pack_smul,RingHom.id_apply]
      rfl }

lemma pos_x (x : Point) (i : Input) : edgeAt (slice x i).1 .x =
    i 0 • edgeAt x .y + i 1 • (edgeAt x .x ×₃ edgeAt x .y) := left _ _

lemma vel_x (x : Point) (i : Input) :
    edgeAt (slice x i).2 .x = i 5 • edgeAt x .x := left _ _

lemma vel_y (x : Point) (i : Input) :
    edgeAt (slice x i).2 .y = i 6 • edgeAt x .x + i 7 • edgeAt x .y := right _ _

lemma pos_y (h : edgeAt (slice x i).1 .y = 0) : i 2 = 0 ∧ i 3 = 0 ∧ i 4 = 0 := by
  have j : col i = 0 := (right _ _).symm.trans h
  exact ⟨congrFun j 0,congrFun j 1,congrFun j 2⟩

end
end Three.ImpulseGeometry
