import ConeAverage

/-! The infinitesimal variations on the cone must include the
kinetic multiplier. Their signs cancel in the indicated combination. -/
namespace Three.System
noncomputable section
open MvPolynomial
variable {R K : Type} [Field R] [Field K] (M : System R K)
    {G b k : Poly K}

def tilt (e : Edge) (G : Poly K) := M.Vd e (M.vel e) G-M.Q e (M.q e) G
def oblique (e : Edge) (G : Poly K) :=
  (M.vel e ⋆₃ M.vel e)*M.W e G-(M.q e ⋆₃ M.vel e)*M.tilt e G
def pulseRhs (e : Edge) (G : Poly K) :=
  M.oblique e G-2*(M.q e ⋆₃ M.q e)*M.shear e G

variable [CharZero K]

lemma pos_action {σ : K →+* K} (s : Fixes M.P σ) (e a)
    (ha : MvPolynomial.map σ ∘ a=a) (f) :
    MvPolynomial.map σ (M.Q e a f)=M.Q e a (MvPolynomial.map σ f) := by
  let z : Poly K →+* Poly K := MvPolynomial.map σ
  have g := (M.position e a).law
  have l : Rule z (z ∘ M.Q e a) := g.post z
  have u : Rule z (M.Q e a ∘ z) := g.pre z
  have eq : (z ∘ M.Q e a)=(M.Q e a ∘ z) := by
    apply l.coordinates (P:=M.P) u
    · intro t ht
      simp only [Function.comp_apply,z,map_C,s.base t ht,(M.position e a).dc t ht,map_zero]
    · intro i
      rw [Function.comp_apply,Function.comp_apply,show z (M.P.pos i)=M.P.pos i from s.pos' i]
      rw [Q,along_q M.free]
      have j (l) : MvPolynomial.map σ (a l)=a l := congrFun ha l
      cases i <;> simp [z,col,pack,map_C,s.base _ (M.lc e),s.base _ (M.rc e),j]
    · intro i
      simp only [Function.comp_apply,z,map_X,Q,along_v M.dX,Pi.zero_apply,map_zero]
  exact congrFun eq f

lemma rhs_rigid (hg : G∈M.H.L) (e : Edge) : Rigid M.P (M.pulseRhs e G) := by
  intro σ s
  have t : MvPolynomial.map σ ∘ M.q e=M.q e :=
    funext fun i => M.H.rigid (M.qL e i) σ s
  have l := (M.velocity e).fixed σ
  simp only [pulseRhs,oblique,tilt,shear,map_sub,map_mul,map_ofNat,M.rigid_W hg e σ s,
    M.H.rigid (M.qv_add e) σ s,M.H.rigid (M.qs_add e) σ s,M.edge_rigid e σ s,
    M.pos_action s _ _ t,M.pos_action s _ _ l,M.vel_action s _ _ l,M.H.rigid hg σ s]

omit [CharZero K] in
lemma kinetic_zero : cut M.kin M.kin=0 := cut_zero.mpr (dvd_refl _)

lemma dV_cone (h : M.D G=M.kin*b) (e a) :
    cut M.kin (M.D (M.Vd e a G))=
    cut M.kin (M.Vd e (M.D ∘ a) G-M.Q e a G+(a ⋆₃ M.vel e)*b) := by
  have v := congrFun (M.DV e a) G
  rw [bracket,h,prodD (M.velocityDer e a).law,M.Vkin] at v
  rw [sub_eq_iff_eq_add.mp v]
  simp only [map_add,map_mul,M.kinetic_zero,zero_mul,add_zero]

lemma dQ_cone (h : M.D G=M.kin*b) (e a) :
    cut M.kin (M.D (M.Q e a G))=cut M.kin (M.Q e (M.D ∘ a) G) := by
  have v := congrFun (M.DQ e a) G
  rw [bracket,h,prodD (M.position e a).law,M.Qkin] at v
  rw [sub_eq_iff_eq_add.mp v]
  simp only [map_add,map_mul,M.kinetic_zero,map_zero,zero_mul,add_zero]

lemma dW_cone (h : M.D G=M.kin*b) (e) :
    cut M.kin (M.D (M.W e G))=cut M.kin (M.tilt e G+(M.q e ⋆₃ M.vel e)*b) := by
  rw [W,M.dV_cone h,M.dq,tilt]

lemma tilt_rate (h : M.D G=M.kin*b) (e) :
    cut M.kin (M.D (M.tilt e G))=cut M.kin (-2*M.shear e G+(M.vel e ⋆₃ M.vel e)*b) := by
  rw [tilt,M.law.sub,map_sub,M.dV_cone h,M.dQ_cone h,M.dq,M.dv,M.V_zero,shear,←map_sub]
  congr 1
  ring

lemma shear_rate (h : M.D G=M.kin*b) (e) :
    cut M.kin (M.D (M.shear e G))=0 := by
  rw [shear,M.dQ_cone h,M.dv,M.Q_zero,map_zero]

#print axioms tilt_rate
end
end Three.System
