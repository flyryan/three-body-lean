import ConeCovectors

/-! The principal term of every residual first integral is killed
on the kinetic cone by every variation preserving angular momentum
there. Equivalent lifts need only agree modulo T. -/
namespace Three
noncomputable section
open MvPolynomial
namespace System
variable {R K E : Type} [Field R] [Field K] [Field E] (M : System R K)
    {ψ : Poly K →+* E} {G : Poly K} {Λ : V E} {k : E} {Y Z : Poly K → Poly K}

def EvaluatesAt (ψ : Poly K →+* E) (G : Poly K) (Λ : V (E)) (k : E) (Y : Poly K → Poly K) :=
  ψ (Y G)=Λ ⋆₃ (ψ ∘ (Y ∘ M.ang)) + k*ψ (Y M.kin)

lemma EvaluatesAt.add {M : System R K}
    (h : M.EvaluatesAt ψ G Λ k Y) (u : M.EvaluatesAt ψ G Λ k Z) :
    M.EvaluatesAt ψ G Λ k (fun p => Y p+Z p) := by
  unfold EvaluatesAt at *
  rw [op_add,map_addv,dot_add,map_add,map_add,h,u]
  ring

lemma eval_Q_at [CharZero K] (h : ∀ e, ψ ∘ M.gradQ e G=(ψ ∘ M.vel e) ×₃ Λ)
    (e a) : M.EvaluatesAt ψ G Λ k (M.Q e a) := by
  unfold EvaluatesAt
  rw [M.Qang,M.Qkin,map_zero,map_cross,mul_zero,add_zero,M.Q_dot,map_dot,h,
    dot_cycle,dot_comm Λ]

lemma eval_V_at [CharZero K]
    (h : ∀ e, ψ ∘ M.gradV e G=Λ ×₃ (ψ ∘ M.q e)+k • (ψ ∘ M.vel e))
    (e a) : M.EvaluatesAt ψ G Λ k (M.Vd e a) := by
  unfold EvaluatesAt
  rw [M.Vang,M.Vkin,map_cross,M.V_dot,map_dot,map_dot,h,dot_add,dot_mul]
  rw [dot_cycle (ψ ∘ a),cycle_dot,dot_cycle Λ]

theorem cone_differential [CharZero K] (i : M.ConePoint ψ) (t : Prime M.kin) (s : ∀ e, M.ConeTest G e) :
    ∃ Λ k, ∀ Y, M.Der Y → M.EvaluatesAt ψ G Λ k Y := by
  obtain ⟨Λ,k,p,q⟩ := i.covectors t s
  refine ⟨Λ,k,?_⟩
  intro Y y
  obtain ⟨x₁,x₂,v₁,v₂,rfl⟩ := y.resolve
  exact ((M.eval_Q_at p .x x₁).add (M.eval_Q_at p .y x₂)).add
    ((M.eval_V_at q .x v₁).add (M.eval_V_at q .y v₂))

lemma cone_killed [CharZero K] (t : Prime M.kin) (s : ∀ e, M.ConeTest G e)
    (y : M.Der Y) (yt : cut M.kin (Y M.kin)=0)
    (yl : ∀ i, cut M.kin (Y (M.ang i))=0) : cut M.kin (Y G)=0 := by
  have _i : (Ideal.span {M.kin}).IsPrime := (Ideal.span_singleton_prime t.ne_zero).mpr t
  apply into_closed (A:=hypersurface M.kin)
  intro F _ _ φ inj
  let ψ := φ.comp (cut M.kin)
  have i : M.ConePoint ψ := fun p => map_eq_zero_iff φ inj
  obtain ⟨Λ,k,l⟩ := M.cone_differential i t s
  have z := l Y y
  have v : ψ ∘ (Y ∘ M.ang)=0 := funext fun j => (i _).mpr (yl j)
  unfold EvaluatesAt at z
  rw [v,dot_zero,(i _).mpr yt,mul_zero,zero_add] at z
  exact (i _).mp z

end System
namespace RealPhase.Data
variable {m : Data} {Y : Poly K → Poly K}

theorem principal_killed (y : m.system.Der Y)
    (yt : cut m.system.kin (Y m.system.kin)=0)
    (yl : ∀ i, cut m.system.kin (Y (m.system.ang i))=0)
    {c : ℝ} {p : Poly K} {n : ℕ} (l : p.totalDegree≤n)
    (u : m.productLevel c∣m.system.flow p) :
    cut m.system.kin (Y (HC n p))=0 := by
  have _i := m.cone_span
  obtain ⟨X',r⟩ := project_cut y.law (cut_zero.mp yt)
  by_cases e : m.system.kin∣HC n p
  · rw [←r.agree,cut_zero.mpr e,r.law.zero]
  obtain ⟨a,na,da,G,_,eg,s⟩ := principal_tests l u e
  have w := m.system.cone_killed m.cone_prime s y yt yl
  rw [←r.agree,eg,r.agree,prodD y.law,y.scalar da,zero_mul,zero_add,map_mul] at w
  exact (mul_eq_zero.mp w).resolve_left (m.cc_nz na)

#print axioms principal_killed
end RealPhase.Data
end
end Three
