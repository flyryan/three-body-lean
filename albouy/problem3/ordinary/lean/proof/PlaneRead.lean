import PlaneLaunch

/-! The open set of launch parameters is realized by true real evaluations
of the phase algebra. -/
namespace Three.RealPhase.Data
noncomputable section
open MvPolynomial

def planeWitness (m : Data) (h : ℝ) : Set State :=
  {s | regular s ∧ (∀ r∈m.planeSet h, observe s r=0) ∧
    observe s (m.derivative planeEq)=0 ∧ observe s (edgeP .x 1)≠0 ∧
    observe s minorXY≠0 ∧ observe s radialY≠0}

namespace Plane
variable (m : Data) (z : Params) (t : ℝ)
abbrev atLaunch := observe (relative (launch m z t))

variable {m z} {h : ℝ} (k : Accept m h z)
include k

lemma Accept.reader : atLaunch m z t=atState ((tri m z).admissible.mpr k.apart)
    (m.launchV (p z) (b z t)).pair := sample_eq _ _

lemma Accept.read_x : atLaunch m z t ∘ edgeP .x=x z := by
  rw [k.reader,at_q,Triple.ex,tri_x]
lemma Accept.read_y : atLaunch m z t ∘ edgeP .y=y z := by
  rw [k.reader,at_q,Triple.ey,tri_y]
lemma Accept.read_u : atLaunch m z t ∘ edgeV .x=
    (m.launchV (p z) (b z t)).b-(m.launchV (p z) (b z t)).a := by
  rw [k.reader,at_v,Triple.ex]
lemma Accept.read_w : atLaunch m z t ∘ edgeV .y=
    (m.launchV (p z) (b z t)).c-(m.launchV (p z) (b z t)).b := by
  rw [k.reader,at_v,Triple.ey]
lemma Accept.read_p : atLaunch m z t ∘ m.P₁=p z := by
  rw [k.reader,m.value_p₁ _ (m.launch_center _ _)]
  simp only [launchV,smul_smul,neg_mul_neg,mul_inv_cancel₀ m.h₁.ne',one_smul]

lemma Accept.eval_params : (atLaunch m z t).comp m.planeParams=eval z := by
  apply MvPolynomial.ringHom_ext
  · intro r
    rw [RingHom.comp_apply,planeParams,eval₂Hom_C,eval_C]
    exact read_scalar (k.valid t) _
  intro i
  rw [RingHom.comp_apply,planeParams,eval₂Hom_X',eval_X]
  fin_cases i
  · exact congrFun (k.read_x t) 0
  · exact congrFun (k.read_x t) 1
  · exact congrFun (k.read_x t) 2
  · exact congrFun (k.read_y t) 0
  · exact congrFun (k.read_y t) 1
  · exact congrFun (k.read_p t) 0
  · exact congrFun (k.read_p t) 1

lemma Accept.read_g : atLaunch m z t planeEq=0 := by
  have a (i) : atLaunch m z t (edgeP .x i)=x z i := congrFun (k.read_x t) i
  have d (i) : atLaunch m z t (edgeP .y i)=y z i := congrFun (k.read_y t) i
  rw [planeEq,map_sub,map_mul,map_mul,a,a,d,d]
  exact k.flat

lemma Accept.read_dg : atLaunch m z t (m.derivative planeEq)=0 := by
  have a (i) : atLaunch m z t (edgeP .x i)=x z i := congrFun (k.read_x t) i
  have d (i) : atLaunch m z t (edgeP .y i)=y z i := congrFun (k.read_y t) i
  have u (i) : atLaunch m z t (edgeV .x i)=
      ((m.launchV (p z) (b z t)).b-(m.launchV (p z) (b z t)).a) i := congrFun (k.read_u t) i
  have w (i) : atLaunch m z t (edgeV .y i)=
      ((m.launchV (p z) (b z t)).c-(m.launchV (p z) (b z t)).b) i := congrFun (k.read_w t) i
  have s (e i) : m.derivative (edgeP e i)=edgeV e i := congrFun (m.dpos e) i
  simp only [planeEq,m.law.sub,prodD m.law,s,map_sub,map_add,map_mul,u,w,a,d]
  exact k.tangent t

lemma Accept.witness : ∃ t, relative (launch m z t)∈m.planeWitness h := by
  obtain ⟨t,c,v⟩ := k.choose
  have ok := k.valid t
  refine ⟨t,(tri m z).admissible.mpr k.apart,?_,k.read_dg t,?_,?_,?_⟩
  · intro r hr
    rcases hr with e|e
    · rw [e];exact k.read_g t
    rcases e with e|⟨i,e⟩
    · rw [e,map_sub,read_energy ok,read_scalar ok]
      exact sub_eq_zero.mpr c
    · rw [←e,map_sub,read_scalar ok]
      exact sub_eq_zero.mpr (congrFun ((read_angular ok).trans (k.angle t)) i)
  · exact ne_of_eq_of_ne (congrFun (k.read_x t) 1) k.x1.ne'
  · have a (i) : atLaunch m z t (edgeP .x i)=x z i := congrFun (k.read_x t) i
    have d (i) : atLaunch m z t (edgeP .y i)=y z i := congrFun (k.read_y t) i
    change atLaunch m z t minorXY ≠ 0
    rw [minorXY,map_sub,map_mul,map_mul,a,a,d,d]
    exact k.area
  · change atLaunch m z t radialY ≠ 0
    rw [radialY,map_dot,k.read_w,k.read_y,m.secondV_eq]
    exact v

omit k in
theorem free (m : Data) (h : ℝ) : realizes m.planeParams (m.planeWitness h) := by
  intro f nf
  by_contra! bad
  apply nf
  apply independent m h
  intro z a
  obtain ⟨t,r⟩ := a.witness
  rw [←a.eval_params t]
  exact bad _ r

#print axioms free
end Plane
end
end Three.RealPhase.Data
