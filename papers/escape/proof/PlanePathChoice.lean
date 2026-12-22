import PlanePathRoot

/-! One explicit state over each admissible six-tuple has positive radial rate. -/
namespace Three.PlanePath
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap PlaneRead Filter Topology
variable {m : Data} {h a b : ℝ} {ℓ n x y : V ℝ} {A : Axes n} {w : Coord} {r : Snapshot}


def second (m : Data) (h : ℝ) (ℓ x y : V ℝ) (a b : ℝ) :=
  let p := one ℓ x y a b
  let q := two ℓ x y p
  q + offset m p q y (h + m.potential (m.body (pack x y))) • y

def state (m : Data) (h : ℝ) (ℓ x y : V ℝ) (a b : ℝ) : Snapshot :=
  (m.body (pack x y),m.launchV (one ℓ x y a b) (second m h ℓ x y a b))

theorem selected (k : Accept m h ℓ x y a b) :
    At m h ℓ x y a b (state m h ℓ x y a b) ∧
      0 < observe (relative (state m h ℓ x y a b)) radialY := by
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
  let t := offset m p q₀ y (h + m.potential tri)
  have w := root m k.ny v
  have cost : m.cost p (q₀+t • y) = h + m.potential tri := w.2.1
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
  change At m h ℓ x y a b r ∧ 0 < φ radialY
  have pos : 0 < φ radialY := by
    rw [radialY,map_dot,show φ ∘ edgeP .y=y from yy,val,at_v,Triple.ey,m.secondV_eq]
    exact w.2.2
  refine ⟨⟨ok,xx,yy,?_,?_,?_,pos.ne',?_⟩,pos⟩
  · change φ (az m)=a
    rw [az,map_dot,xx,pp]
    exact read_one ℓ a b k.area
  · change φ (bz m)=b
    rw [bz,map_dot,yy,pp]
    exact read_two ℓ a b k.area
  · change φ area2≠0
    rw [area2,map_dot,normalXY,map_cross,xx,yy,cross_sq]
    exact k.area
  · intro u z
    have pn := one_in_plane ℓ a b u z
    refine ⟨tx.symm ▸ u,ty.symm ▸ z,?_⟩
    exact plane_vel m pn (two_in_plane ℓ u z pn t)

end
end Three.PlanePath
