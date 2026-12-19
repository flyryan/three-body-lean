import Energy

/-! Any variation killing T and L kills the leading form of every
conserved polynomial. Fraction-field coefficients occur only in
the linear combination of differentials. -/
namespace Three.System
noncomputable section
open MvPolynomial
variable {R K : Type*} [Field R] [Field K] (M : System R K)
  {G : Poly K} {Λ : V (Fr K)} {k : Fr K}
  {Y Z : Poly K → Poly K}

def Evaluates (G : Poly K) (Λ : V (Fr K)) (k : Fr K) (Y : Poly K → Poly K) :=
  inc K (Y G)=Λ ⋆₃ (inc K ∘ (Y ∘ M.ang)) + k*inc K (Y M.kin)

lemma Evaluates.add {M : System R K}
    (h : M.Evaluates G Λ k Y) (u : M.Evaluates G Λ k Z) :
    M.Evaluates G Λ k (fun p => Y p+Z p) := by
  unfold Evaluates at *
  rw [op_add,map_addv,dot_add,map_add,map_add,h,u]
  ring

lemma eval_Q [CharZero K] (h : ∀ e, inc K ∘ M.gradQ e G=(inc K ∘ M.vel e) ×₃ Λ)
    (e a) : M.Evaluates G Λ k (M.Q e a) := by
  unfold Evaluates
  rw [M.Qang,M.Qkin,map_zero,map_cross,mul_zero,add_zero,M.Q_dot,map_dot,h,
    dot_cycle,dot_comm Λ]

lemma eval_V [CharZero K]
    (h : ∀ e, inc K ∘ M.gradV e G=Λ ×₃ (inc K ∘ M.q e)+k • (inc K ∘ M.vel e))
    (e a) : M.Evaluates G Λ k (M.Vd e a) := by
  unfold Evaluates
  rw [M.Vang,M.Vkin,map_cross,M.V_dot,map_dot,map_dot,h,dot_add,dot_mul]
  rw [dot_cycle (inc K ∘ a),cycle_dot,dot_cycle Λ]

theorem differential [CharZero K] (s : ∀ e, M.Regular e G) (d : M.D G=0) :
    ∃ Λ k, ∀ Y, M.Der Y → M.Evaluates G Λ k Y := by
  obtain ⟨Λ,k,p,q⟩ := M.covectors s d
  refine ⟨Λ,k,?_⟩
  intro Y y
  obtain ⟨x₁,x₂,v₁,v₂,rfl⟩ := y.resolve
  exact ((M.eval_Q p .x x₁).add (M.eval_Q p .y x₂)).add
    ((M.eval_V q .x v₁).add (M.eval_V q .y v₂))

theorem infinitesimal [CharZero K] (y : M.Der Y) (yt : Y M.kin=0)
    (yl : ∀ i, Y (M.ang i)=0) {p} (hp : M.flow p=0) (np : p≠0) :
    Y (HC p.totalDegree p)=0 := by
  obtain ⟨a,na,da,G,_,eg,d,s⟩ := M.leading hp np
  obtain ⟨Λ,k,r⟩ := M.differential s d
  have z := r Y y
  have v : inc K ∘ (Y ∘ M.ang)=0 := funext fun i => by
    simp only [Function.comp_apply,yl,map_zero,Pi.zero_apply]
  unfold Evaluates at z
  rw [v,dot_zero,yt,map_zero,mul_zero,zero_add] at z
  have b := (map_eq_zero_iff _ (inc_inj K)).mp z
  rw [eg,prodD y.law,y.scalar da,zero_mul,zero_add] at b
  exact (mul_eq_zero.mp b).resolve_left (C_ne_zero.mpr na)

#print axioms differential
#print axioms infinitesimal
end
end Three.System
