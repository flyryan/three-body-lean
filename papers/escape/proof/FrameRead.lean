import FrameOpen

/-! The free initial coordinates are read back at actual regular states.
Normal directions of velocities are included in the planar case. -/
namespace Three.RealPhase.Data.Frame
noncomputable section

def inPlane (ℓ : V ℝ) (r : Snapshot) :=
  (r.1.b-r.1.a) ⋆₃ ℓ=0 ∧ (r.1.c-r.1.b) ⋆₃ ℓ=0 ∧
  (r.2.b-r.2.a) ⋆₃ ℓ=0 ∧ (r.2.c-r.2.b) ⋆₃ ℓ=0

def area2 : Phase := normalXY ⋆₃ normalXY
def az (m : Data) := Xcol ⋆₃ m.P₁
def bz (m : Data) := Ycol ⋆₃ m.P₁
def work (S : Set Snapshot) : Set State :=
  {s | s∈relative '' S ∧ observe s area2≠0 ∧ observe s radialY≠0}

structure At (m : Data) (h : ℝ) (ℓ x y : V ℝ) (a b : ℝ) (r : Snapshot) : Prop where
  shell : r∈m.shell h ℓ
  rx : observe (relative r) ∘ Xcol=x
  ry : observe (relative r) ∘ Ycol=y
  ra : observe (relative r) (az m)=a
  rb : observe (relative r) (bz m)=b
  area : observe (relative r) area2≠0
  radial : observe (relative r) radialY≠0
  planar : x ⋆₃ ℓ=0 → y ⋆₃ ℓ=0 → inPlane ℓ r

lemma plane_vel (m : Data) {ℓ p q : V ℝ} (u : p ⋆₃ ℓ=0) (v : q ⋆₃ ℓ=0) :
    let V := m.launchV p q
    (V.b-V.a) ⋆₃ ℓ=0 ∧ (V.c-V.b) ⋆₃ ℓ=0 := by
  simp [launchV,add_dot,sub_dot,mul_dot,u,v]

variable {m : Data} {h a b : ℝ} {ℓ x y : V ℝ}

theorem Accept.lift (k : Accept m h ℓ x y a b) :
    ∃ r, At m h ℓ x y a b r := by
  let tri := m.body (pack x y)
  have tx : tri.b-tri.a=x := by
    rw [←tri.ex,show tri=m.body _ from rfl,m.body_pair]
    exact funext fun _ => at_x _ _
  have ty : tri.c-tri.b=y := by
    rw [←tri.ey,show tri=m.body _ from rfl,m.body_pair]
    exact funext fun _ => at_y _ _
  have tz : tri.c-tri.a=x+y := by rw [←tx,←ty];abel
  have apart : tri.apart := by
    have n := k.nx
    have u := k.ny
    have r := k.nz
    rw [←tx] at n
    rw [←ty] at u
    rw [←tz] at r
    exact ⟨(sub_ne_zero.mp n).symm,(sub_ne_zero.mp u).symm,(sub_ne_zero.mp r).symm⟩
  let p := one ℓ x y a b
  let q₀ := two ℓ x y p
  have v : m.cost p q₀<h+m.potential tri := by
    have hy := Real.sqrt_pos.mpr (norm_positive k.ny)
    have hz := Real.sqrt_pos.mpr (norm_positive k.nz)
    rw [potential,tx,ty,tz]
    exact k.room.trans (add_lt_add_right
      ((lt_add_of_pos_right _ (div_pos (mul_pos (mul_pos m.hG m.h₂) m.h₃) hy)).trans
        (lt_add_of_pos_right _ (div_pos (mul_pos (mul_pos m.hG m.h₁) m.h₃) hz))) _)
  obtain ⟨t,_,cost,w⟩ := m.choose_second k.ny v
  let q := q₀+t • y
  let r : Snapshot := (tri,m.launchV p q)
  have ok : r∈m.shell h ℓ := by
    refine ⟨⟨apart,m.body_centered _,m.launch_center p q⟩,sub_eq_iff_eq_add.mpr cost,?_⟩
    change m.angular tri (m.launchV p q)=ℓ
    rw [m.launch_angle,tx,ty]
    exact solve_angular ℓ (read_three ℓ a b k.area) k.ny t
  let φ := observe (relative r)
  have val : φ=atState (tri.admissible.mpr apart) (m.launchV p q).pair := sample_eq _ _
  have xx : φ ∘ Xcol=x := by rw [val,Xcol,at_q,Triple.ex,tx]
  have yy : φ ∘ Ycol=y := by rw [val,Ycol,at_q,Triple.ey,ty]
  have pp : φ ∘ m.P₁=p := by
    rw [val,m.value_p₁ _ (m.launch_center _ _)]
    simp only [launchV,smul_smul,neg_mul_neg,mul_inv_cancel₀ m.h₁.ne',one_smul]
  refine ⟨r,ok,xx,yy,?_,?_,?_,?_,?_⟩
  · change φ (az m)=a
    rw [az,map_dot,xx,pp]
    exact read_one ℓ a b k.area
  · change φ (bz m)=b
    rw [bz,map_dot,yy,pp]
    exact read_two ℓ a b k.area
  · change φ area2≠0
    rw [area2,map_dot,normalXY,map_cross,xx,yy,cross_sq]
    exact k.area
  · change φ radialY≠0
    rw [radialY,map_dot,show φ ∘ edgeP .y=y from yy,val,at_v,Triple.ey,m.secondV_eq]
    exact w
  · intro u z
    have pn := one_in_plane ℓ a b u z
    refine ⟨tx.symm ▸ u,ty.symm ▸ z,?_⟩
    exact plane_vel m pn (two_in_plane ℓ u z pn t)

#print axioms Accept.lift
end
end Three.RealPhase.Data.Frame
