import PlaneRelation

/-! At a lineup an angular-preserving velocity change moves the
normal derivative in a transverse direction. Its coefficient cannot
vanish at real positions for positive masses. -/
namespace Three.RealPhase.Data.Restriction
noncomputable section

section
variable {A : Type} [CommRing A]

def arm (x y e : V A) : V A := (x ⋆₃ y) • e
def leg (x e : V A) : V A := (-(x ⋆₃ x)) • e
def swing (i j k : A) (x y e : V A) :=
  (i • arm x y e-j • leg x e) ×₃ y+x ×₃ (k • leg x e-j • arm x y e)

lemma tilt (x y e : V A) (h : x ×₃ y=0) : x ×₃ arm x y e+y ×₃ leg x e=0 := by
  have w : x ×₃ (x ×₃ y)=0 := by rw [h,cross_zero]
  rw [double_cross,sub_eq_zero] at w
  rw [arm,leg,cross_scaled,cross_scaled,neg_smul,←scaled_cross,←scaled_cross,w,add_neg_cancel]

lemma swing_line (x e : V A) (i j k t : A) :
    swing i j k x (t • x) e=
      (-((x ⋆₃ x)*(i*t^2+2*j*t+k))) • (x ×₃ e) := by
  simp only [swing,arm,leg,dot_mul,smul_smul,←sub_smul,cross_scaled,scaled_cross,
    cross_flip e x,smul_neg,←neg_smul,←add_smul]
  congr 1
  ring
end

lemma tilt_real {x y : V ℝ} (k : x≠0) (h : x ×₃ y=0) :
    ∃ t : ℝ, y=t • x := by
  have u := double_cross x x y
  rw [h,cross_zero,eq_comm,sub_eq_zero] at u
  refine ⟨(x ⋆₃ x)⁻¹*(x ⋆₃ y),?_⟩
  rw [←smul_smul,u,smul_smul,inv_mul_cancel₀ (norm_positive k).ne',one_smul]

lemma swing_zero (m : Data) {x y e : V ℝ} (k : x≠0) (h : x ×₃ y=0)
    (l : swing (α m) (β m) (γ m) x y e=0) : x ×₃ e=0 := by
  obtain ⟨t,rfl⟩ := tilt_real k h
  rw [swing_line] at l
  have r : 0<α m*t^2+2*β m*t+γ m := by
    have u := inv_pos.mpr m.h₁
    have v := inv_pos.mpr m.h₂
    have w := inv_pos.mpr m.h₃
    unfold α β γ
    nlinarith [mul_nonneg u.le (_root_.sq_nonneg t),mul_nonneg v.le (_root_.sq_nonneg (t+1))]
  exact (smul_eq_zero.mp l).resolve_left (neg_ne_zero.mpr (mul_ne_zero
    (norm_positive k).ne' r.ne'))

lemma swing_eval (m : Data) (x y e : V Phase) {r : Snapshot} (v : m.Valid r) :
    let φ := observe (relative r)
    φ ∘ swing m.c11 m.c12 m.c22 x y e =
      swing (α m) (β m) (γ m) (φ ∘ x) (φ ∘ y) (φ ∘ e) := by
  simp only [swing,arm,leg,map_addv,map_cross,map_subv,smap,map_dot,map_neg,c11,c12,c22,
    read_scalar v,α,β,γ]

lemma normal_step (m : Data) (e : V Phase) :
    m.impulse (arm Xcol Ycol e) (leg Xcol e) ∘ (m.derivative ∘ normalXY)=
      swing m.c11 m.c12 m.c22 Xcol Ycol e := by
  rw [normalXY,Xcol,Ycol,dif_cross m.law,m.dpos,m.dpos,dif_add (m.impulse_law _ _),
    dif_cross (m.impulse_law _ _),dif_cross (m.impulse_law _ _),m.fixed_col,m.fixed_col,
    m.impulse_ve1,m.impulse_ve2,cross_zero,zero_cross,add_zero,zero_add]
  rfl

end
end Three.RealPhase.Data.Restriction
