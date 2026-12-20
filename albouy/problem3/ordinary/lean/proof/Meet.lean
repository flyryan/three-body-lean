import Vector

/-!
# A two-time incidence obstruction on a free hypersurface

Write the two label directions as columns. The test direction is the
first one. All other directions are normalized to (b,1). At two distinct
free times the first squared length cannot vanish along with another,
possibly a different one. The proof is infinitesimal and works over any
field of characteristic zero. No parametrization of the hypersurface,
dimension estimate, or smoothness assertion over the reals is needed.
-/

namespace Three
noncomputable section

variable {F : Type*} [Field F] [CharZero F]

def lengthAt (x u : V F) (t : F) := (x+t • u) ⋆₃ (x+t • u)

omit [CharZero F] in
lemma length_expand (x u : V F) (t : F) :
    lengthAt x u t = u ⋆₃ u*t^2+2*(x ⋆₃ u)*t+x ⋆₃ x := by
  unfold lengthAt
  simp only [add_dot,dot_add,dot_mul,mul_dot,dot_comm u x]
  ring

/-- Constant initial position and velocity imply that a chosen zero time
can also be treated as constant after adjoining it. -/
lemma frozen (J : Jet F) {x u : V F} {t : F} (hx : J.vec x 0) (hu : J.vec u 0)
    (nu : u ⋆₃ u ≠ 0) (ht : lengthAt x u t = 0) :
    ∃ K : Jet F, (∀ a b, J.atPair a b → K.atPair a b) ∧ K.atPair t 0 := by
  have xx : J.atPair (x ⋆₃ x) 0 := by simpa using J.vdot hx hx
  have xu : J.atPair (x ⋆₃ u) 0 := by simpa using J.vdot hx hu
  have uu : J.atPair (u ⋆₃ u) 0 := by simpa using J.vdot hu hu
  let z := u ⋆₃ u*t+x ⋆₃ u
  have hz : J.atPair (z*z) 0 := by
    have e : z*z=(x ⋆₃ u)*(x ⋆₃ u)-(u ⋆₃ u)*(x ⋆₃ x) := by
      rw [length_expand] at ht
      dsimp [z]
      linear_combination (u ⋆₃ u)*ht
    rw [e]
    exact J.csub (J.cmul xu xu) (J.cmul uu xx)
  let G := J.withRoot z hz
  refine ⟨G.fractions,fun _ _ ha => G.intoFrac (J.keep hz ha),?_⟩
  have e : (z-x ⋆₃ u)*(u ⋆₃ u)⁻¹=t := by
    dsimp [z]
    field_simp
    ring
  exact e ▸ G.fractions.cmul (G.intoFrac (G.csub (J.root hz) (J.keep hz xu)))
    (G.cinv (J.keep hz uu))

/-- The coefficient field may be fixed by the tangents. Only the two
slopes actually used in this instance need to be in it. -/
def Tangents (x y u w g h : V F) (b c : F) : Prop :=
  ∀ du dw : V F, g ⋆₃ du + h ⋆₃ dw = 0 →
    ∃ J : Jet F, J.vec x 0 ∧ J.vec y 0 ∧ J.vec u du ∧ J.vec w dw ∧
      J.atPair b 0 ∧ J.atPair c 0

def normalAt (x y u w : V F) (t b : F) :=
  w + b • u + t⁻¹ • (y+b • x)

omit [CharZero F] in
lemma normal_zero {x y u w : V F} {t b : F} (nt : t ≠ 0)
    (e : lengthAt (y+b • x) (w+b • u) t = 0) :
    normalAt x y u w t b ⋆₃ normalAt x y u w t b = 0 := by
  have he : normalAt x y u w t b = t⁻¹ • ((y+b • x)+t • (w+b • u)) := by
    rw [smul_add,inv_smul_smul₀ nt,add_comm]
    rfl
  unfold lengthAt at e
  rw [he,mul_dot,dot_mul,e,mul_zero,mul_zero]

omit [CharZero F] in
lemma Jet.normal (J : Jet F) {x y u w dw : V F} {t b : F}
    (hx : J.vec x 0) (hy : J.vec y 0) (hu : J.vec u 0) (hw : J.vec w dw)
    (ht : J.atPair t⁻¹ 0) (hb : J.atPair b 0) :
    J.vec (normalAt x y u w t b) dw := by
  simpa [normalAt] using J.vadd (J.vadd hw (J.vleft hb hu))
    (J.vleft ht (J.vadd hy (J.vleft hb hx)))

lemma Jet.null_orthogonal (J : Jet F) {n d : V F} (hn : J.vec n d)
    (en : n ⋆₃ n = 0) : n ⋆₃ d = 0 := by
  have e := J.vanishes (J.vdot hn hn) en
  rw [dot_comm d n] at e
  exact (mul_eq_zero.mp (show (2:F)*(n ⋆₃ d)=0 by linear_combination e)).resolve_left
    (by norm_num)

/-- Two null vectors cannot move identically in all directions of a
plane unless they coincide. A zero normal is impossible as well. -/
lemma two_null {h n p : V F}
    (hn : n ⋆₃ n = 0) (hp : p ⋆₃ p = 0)
    (motion : ∀ d : V F, h ⋆₃ d = 0 → ∃ J : Jet F, J.vec n d ∧ J.vec p d) :
    h≠0 ∧ n=p := by
  have an (d) (hd : h ⋆₃ d=0) : n ⋆₃ d=0 := by
    obtain ⟨J,jn,_⟩ := motion d hd
    exact J.null_orthogonal jn hn
  have ap (d) (hd : h ⋆₃ d=0) : p ⋆₃ d=0 := by
    obtain ⟨J,_,jp⟩ := motion d hd
    exact J.null_orthogonal jp hp
  obtain ⟨s,es⟩ := ann an
  obtain ⟨t,et⟩ := ann ap
  constructor
  · intro h0
    obtain ⟨J,jn,_⟩ := motion (unit 0) (by simp [h0])
    have bad := J.vvanish jn (by simp [es,h0])
    simpa [unit] using congrFun bad 0
  · apply sub_eq_zero.mp
    apply kernel_line (g:=h)
    intro d hd i j
    obtain ⟨J,jn,jp⟩ := motion d hd
    have diff : J.vec (n-p) 0 := by simpa using J.vsub jn jp
    have wedges : (n-p) i*n j-(n-p) j*n i=0 := by
      simp only [es,et,Pi.sub_apply,Pi.smul_apply,smul_eq_mul];ring
    exact sub_eq_zero.mp (J.vanishes
      (J.sub (J.left (diff i) (jn j)) (J.left (diff j) (jn i))) wedges)

lemma two_meetings {x y u w g h : V F} {t s b c : F}
    (xy : x ×₃ y ≠ 0) (ny : y+b • x ≠ 0)
    (nu : u ⋆₃ u ≠ 0)
    (tangent : Tangents x y u w g h b c)
    (nt : t≠0) (ns : s≠0) (ne : t ≠ s)
    (et : lengthAt x u t = 0) (es : lengthAt x u s = 0)
    (first : lengthAt (y+b • x) (w+b • u) t = 0)
    (second : lengthAt (y+c • x) (w+c • u) s = 0) : False := by
  have mode (d : V F) (hd : h ⋆₃ d=0) :
      ∃ J : Jet F, J.vec (normalAt x y u w t b) d ∧ J.vec (normalAt x y u w s c) d := by
    obtain ⟨J,hx,hy,hu,hw,hb,hc⟩ := tangent 0 d (by simp [hd])
    obtain ⟨P,ep,pt⟩ := frozen J hx hu nu et
    obtain ⟨Q,eq,qs⟩ := frozen P (fun i => ep _ _ (hx i)) (fun i => ep _ _ (hu i)) nu es
    have into (a a' : F) (ha : J.atPair a a') : Q.fractions.atPair a a' :=
      Q.intoFrac (eq _ _ (ep _ _ ha))
    refine ⟨Q.fractions,?_,?_⟩
    · exact Q.fractions.normal (fun i => into _ _ (hx i)) (fun i => into _ _ (hy i))
        (fun i => into _ _ (hu i)) (fun i => into _ _ (hw i))
        (Q.cinv (eq _ _ pt)) (into _ _ hb)
    · exact Q.fractions.normal (fun i => into _ _ (hx i)) (fun i => into _ _ (hy i))
        (fun i => into _ _ (hu i)) (fun i => into _ _ (hw i))
        (Q.cinv qs) (into _ _ hc)
  obtain ⟨nh,E⟩ := two_null (normal_zero nt first) (normal_zero ns second) mode
  by_cases bc : b=c
  · subst c
    unfold normalAt at E
    have ee := add_left_cancel E
    have z : (t⁻¹-s⁻¹) • (y+b • x) = 0 := by rw [sub_smul,ee,sub_self]
    obtain ⟨i,hi⟩ := exists_coord ny
    exact (sub_ne_zero.mpr (inv_injective.ne ne)) ((mul_eq_zero.mp (congrFun z i)).resolve_right hi)
  have det : (x ×₃ y) ⋆₃ u = 0 := by
    have r := congrArg (fun v => (x ×₃ y) ⋆₃ v) E
    simp only [normalAt,dot_add,dot_mul,cross_dot_l,cross_dot_r] at r
    exact (mul_eq_zero.mp (show (b-c)*((x ×₃ y) ⋆₃ u)=0 by linear_combination r)).resolve_left
      (sub_ne_zero.mpr bc)
  obtain ⟨i,hi⟩ := exists_coord xy
  obtain ⟨dw,ed⟩ := dot_choose nh (-(g ⋆₃ unit i))
  obtain ⟨J,hx,hy,hu,_⟩ := tangent (unit i) dw (by rw [ed,add_neg_cancel])
  have hxy : J.vec (x ×₃ y) 0 := by
    have e : (0 ×₃ y) + (x ×₃ 0) = (0 : V F) := by
      funext j
      fin_cases j <;> simp [cross]
    exact e ▸ J.vcross hx hy
  have e := J.vanishes (J.vdot hxy hu) det
  exact hi (by simpa using e)

#print axioms two_meetings
end
end Three
