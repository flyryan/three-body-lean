import Brackets
/-! Free derivatives of the weighted velocity variation. The
coefficient of degree two is precisely a position shear. -/
namespace Three.System
noncomputable section
open MvPolynomial
variable {R K : Type*} [Field R] [Field K] [CharZero K] (M : System R K)
    {G : Poly K}

def W (e : Edge) := M.Vd e (M.q e)

lemma dQ (h : M.D G=0) (e a) : M.D (M.Q e a G)=M.Q e (M.D ∘ a) G := by
  simpa only [bracket,h,(M.position e a).law.zero,sub_zero] using congrFun (M.DQ e a) G

lemma dV (h : M.D G=0) (e a) :
    M.D (M.Vd e a G)=M.Vd e (M.D ∘ a) G - M.Q e a G := by
  simpa only [bracket,h,(M.velocityDer e a).law.zero,sub_zero] using congrFun (M.DV e a) G

lemma dW (h : M.D G=0) (e) :
    M.D (M.W e G)=M.Vd e (M.vel e) G - M.Q e (M.q e) G := by
  rw [W,M.dV h,M.dq]

lemma dS (h : M.D G=0) (e) : M.D (M.shear e G)=0 := by
  rw [shear,M.dQ h,M.dv,M.Q_zero]

lemma ddW (h : M.D G=0) (e) : M.D (M.D (M.W e G))= -2*M.shear e G := by
  rw [M.dW h,M.law.sub,M.dV h,M.dQ h,M.dv,M.dq,M.V_zero,shear]
  ring

lemma dddW (h : M.D G=0) (e) : M.D (M.D (M.D (M.W e G)))=0 := by
  rw [M.ddW h,prodD M.law,M.law.neg,dif_two M.law,M.dS h];ring

lemma sQ {r} (h : M.shear r G=0) (e a) :
    M.shear r (M.Q e a G)=M.Q e (M.shear r ∘ a) G := by
  simpa only [bracket,h,(M.position e a).law.zero,sub_zero] using congrFun (M.SQ r e a) G

lemma sV {r} (h : M.shear r G=0) (e a) :
    M.shear r (M.Vd e a G)=M.Vd e (M.shear r ∘ a) G - M.B e r*M.Q r a G := by
  simpa only [bracket,h,(M.velocityDer e a).law.zero,sub_zero] using congrFun (M.SV r e a) G

lemma sW {r} (h : M.shear r G=0) (e) :
    M.shear r (M.W e G)=M.B r e*(M.Vd e (M.vel r) G - M.Q r (M.q e) G) := by
  rw [W,M.sV h,M.Sq,M.V_scale,M.symmetric r e]
  ring

lemma sSelf (h : M.D G=0) {e} (s : M.shear e G=0) :
    M.shear e (M.W e G)=M.B e e*M.D (M.W e G) := by rw [M.sW s,M.dW h]

lemma ssW {r} (h : M.shear r G=0) (e) :
    M.shear r (M.shear r (M.W e G))=0 := by
  have y := M.shearDer r
  rw [M.sW h,prodD y.law,y.B0,y.law.sub,M.sV h,M.sQ h,M.Sv,M.Sq,M.V_zero,M.Q_scale]
  rw [show M.Q r (M.vel r) G=0 from h]
  ring

omit [CharZero K] in
lemma qs_add (e) : M.q e ⋆₃ M.q e∈M.H.L := by
  have k (i) := M.H.L.mul_mem (M.qL e i) (M.qL e i)
  exact M.H.L.add_mem (M.H.L.add_mem (k 0) (k 1)) (k 2)
omit [CharZero K] in
lemma qv_add (e) : M.q e ⋆₃ M.vel e∈M.H.L := by
  have k (i) := M.H.L.mul_mem (M.qL e i) (M.vL e i)
  exact M.H.L.add_mem (M.H.L.add_mem (k 0) (k 1)) (k 2)

lemma vel_action {σ : K →+* K} (s : Fixes M.P σ) (e a)
    (ha : MvPolynomial.map σ ∘ a=a) (f) :
    MvPolynomial.map σ (M.Vd e a f)=M.Vd e a (MvPolynomial.map σ f) := by
  let z : Poly K →+* Poly K := MvPolynomial.map σ
  have g := (M.velocityDer e a).law
  have l : Rule z (z ∘ M.Vd e a) := g.post z
  have u : Rule z (M.Vd e a ∘ z) := g.pre z
  have eq : (z ∘ M.Vd e a)=(M.Vd e a ∘ z) := by
    apply l.coordinates (P:=M.P) u
    · intro t _
      simp only [Function.comp_apply,z,Vd,map_C,derivVec_C,map_zero]
    · intro i
      rw [Function.comp_apply,Function.comp_apply,show z (M.P.pos i)=M.P.pos i from s.pos' i]
      rw [Vd,Cover.pos,derivVec_C,map_zero]
    · intro i
      simp only [Function.comp_apply,z,map_X,Vd,derivVec_X]
      have j (k) : MvPolynomial.map σ (a k)=a k := congrFun ha k
      cases i <;> simp [col,pack,map_C,s.base _ (M.lc e),s.base _ (M.rc e),j]
  exact congrFun eq f

lemma rigid_W (hg : G∈M.H.L) (e) : Rigid M.P (M.W e G) := by
  intro σ s
  have t : MvPolynomial.map σ ∘ M.q e=M.q e :=
    funext fun i => M.H.rigid (M.qL e i) σ s
  rw [W,M.vel_action s e _ t,M.H.rigid hg σ s]

def Regular (e : Edge) (G : Poly K) :=
  M.shear e G=0 ∧ ∃ p∈M.H.L,
     det2 (M.q e) (M.vel e)*p=(M.q e ⋆₃ M.vel e)*M.W e G-(M.q e ⋆₃ M.q e)*M.D (M.W e G)

theorem first_test (h : M.D G=0) (hg : G∈M.H.L) (e) {p}
    (eq : Pulse M.D (M.q e ⋆₃ M.q e) (M.q e ⋆₃ M.vel e) (M.W e G) p) :
    M.Regular e G := by
  obtain ⟨z,rest⟩ := M.H.single M.free M.dc (M.dq e) (M.dv e)
    (a:=M.edge e) rfl (M.velocity e) (M.rho_sq e) (M.edge_nz e)
    (M.H.rigid (M.qs_add e)) (M.H.rigid (M.qv_add e))
    (M.rigid_W hg e) eq (M.dddW h e)
  rw [M.ddW h] at z
  exact ⟨(mul_eq_zero.mp z).resolve_left (by norm_num),rest⟩

#print axioms first_test
end
end Three.System
