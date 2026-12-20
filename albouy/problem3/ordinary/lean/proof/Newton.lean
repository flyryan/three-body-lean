import Obstruction

/-! Newtonian accelerations in consecutive-edge coordinates.
The signs below correspond to x=r₂-r₁, y=r₃-r₂ and
z=r₃-r₁. The mass coupling κ(e) includes the gravitational
constant and both endpoint masses. -/
namespace Three.System
noncomputable section
open MvPolynomial
variable {R K : Type*} [Field R] [Field K] (M : System R K)
    {G : Poly K}

def strength (e : Edge) := M.κ e/(M.rho e)^3
def push (e : Edge) := pack ((M.lcol e * M.strength e) • M.edge e)
  ((M.rcol e * M.strength e) • M.edge e)
def acceleration (i : Idx) := -(M.push .x i+M.push .y i+M.push .z i)
def flow := motion M.D M.acceleration

lemma flow_law : Law M.flow := motion_law M.law M.acceleration
lemma flow_C (k) : M.flow (C k)=M.D (C k) := motion_C _ _
lemma flow_X (i) : M.flow (X i)=C (M.acceleration i) := motion_X M.dX _ _
lemma flowDer : M.Der M.flow :=
  ⟨M.flow_law,fun t ht => (M.flow_C t).trans (M.dc t ht)⟩

lemma push_C (e i) : C (M.push e i)=C (M.strength e)*M.col e (M.q e) i := by
  cases i <;> simp [push,col,q,pack,coeffs] <;> ring

def F (e : Edge) (G : Poly K) := C (M.strength e)*M.W e G
lemma force_eq (p) : force M.acceleration p= -(M.F .x p+M.F .y p+M.F .z p) := by
  unfold F W Vd force derivVec
  simp only [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Function.comp_apply,acceleration,map_neg,map_add,M.push_C]
  ring

lemma force_weighted (p) :
    M.flow p=M.D p-(M.F .x p+M.F .y p+M.F .z p) := by
  rw [flow,motion,M.force_eq,sub_eq_add_neg]

lemma flow_q (e) : M.flow ∘ M.q e=M.vel e :=
  funext fun i => (M.flow_C _).trans (congrFun (M.dq e) i)

variable [CharZero K]

lemma rho_rate (e) :
    C (M.rho e)*M.D (C (M.rho e))=M.q e ⋆₃ M.vel e := by
  have t := congrArg M.D (M.length e)
  rw [prodD M.law,dif_sq M.law,M.dq] at t
  have n : (2:Poly K)≠0 := by
    intro z
    have eq := congrArg (eval (0 : Idx → K)) z
    simp only [map_ofNat,map_zero] at eq
    exact absurd eq (by norm_num)
  apply mul_left_cancel₀ n
  linear_combination t

lemma weight_fixed (hg : G∈M.H.L) {σ : K →+* K} (s : Fixes M.P σ) {e}
    (eq : σ (M.rho e)=M.rho e) : MvPolynomial.map σ (M.F e G)=M.F e G := by
  rw [F,map_mul,M.rigid_W hg e σ s,map_C,strength,map_div₀,map_pow,eq,s.base _ (M.coupling e)]

lemma weight_odd (hg : G∈M.H.L) {σ : K →+* K} (s : Fixes M.P σ) {e}
    (eq : σ (M.rho e)= -M.rho e) : MvPolynomial.map σ (M.F e G)= -M.F e G := by
  rw [F,map_mul,M.rigid_W hg e σ s,map_C,strength,map_div₀,map_pow,eq,s.base _ (M.coupling e)]
  rw [show (-M.rho e)^3= -(M.rho e)^3 by ring,div_neg_eq_neg_div,map_neg,neg_mul]

lemma odd_first (hg : G∈M.H.L) {p}
    (second : M.D p=M.F .x G+M.F .y G+M.F .z G) (e : Edge) :
    ∃ t, M.D t=2*M.F e G := by
  have b := M.H.holds
  have u := M.H.independent M.free M.dc
  have rev {σ} (s : Fixes M.P σ) :
      M.D (p-MvPolynomial.map σ p)=M.F .x G+M.F .y G+M.F .z G-
        (MvPolynomial.map σ (M.F .x G)+MvPolynomial.map σ (M.F .y G)+
         MvPolynomial.map σ (M.F .z G)) := by
    rw [M.law.sub,←s.diff M.free M.dc,second,map_add,map_add]
  cases e with
  | x =>
    obtain ⟨σ,s,_,a,y,z⟩ := sign_change b u (x:= -M.P.a) (y:=M.P.b) (z:=M.P.c)
      (by ring) rfl rfl
    refine ⟨_,(rev s).trans ?_⟩
    rw [M.weight_odd (e:=.x) hg s a,M.weight_fixed (e:=.y) hg s y,M.weight_fixed (e:=.z) hg s z]
    ring
  | y =>
    obtain ⟨σ,s,_,a,y,z⟩ := sign_change b u (x:= M.P.a) (y:= -M.P.b) (z:=M.P.c)
      rfl (by ring) rfl
    refine ⟨_,(rev s).trans ?_⟩
    rw [M.weight_fixed (e:=.x) hg s a,M.weight_odd (e:=.y) hg s y,M.weight_fixed (e:=.z) hg s z]
    ring
  | z =>
    obtain ⟨σ,s,_,a,y,z⟩ := sign_change b u (x:= M.P.a) (y:=M.P.b) (z:= -M.P.c)
      rfl rfl (by ring)
    refine ⟨_,(rev s).trans ?_⟩
    rw [M.weight_fixed (e:=.x) hg s a,M.weight_fixed (e:=.y) hg s y,M.weight_odd (e:=.z) hg s z]
    ring

end
end Three.System
