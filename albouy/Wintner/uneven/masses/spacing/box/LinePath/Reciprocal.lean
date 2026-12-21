module

public import LinePath.Homogeneous
public import Mathlib.Analysis.Polynomial.Basic

@[expose] public section
noncomputable section
namespace LinePath
open LineGuard LineSeries Four Set Filter Topology
open scoped Matrix Classical
open Polynomial
variable {n k m : ℕ} {flat : Prop} {d : Seed ℝ}

/-- A reciprocal expansion with no pole in the second polynomial bounds the degree. -/
lemma reciprocal {P Q : ℝ[X]} (h : ∀ᶠ t:ℝ in atTop, P.eval t=t^n*Q.eval t⁻¹) :
    P.natDegree≤n := by
  by_contra! hn
  have ne : P≠0:=by rintro rfl; simp at hn
  have g : (X^n:ℝ[X]).degree < P.degree := degree_lt_degree (by rw [natDegree_X_pow];exact hn)
  have f := (div_tendsto_atTop_zero_of_degree_lt g).mul
    (((Q.continuous).tendsto 0).comp tendsto_inv_atTop_zero)
  have z : (fun x:ℝ => eval x (X^n) / P.eval x * Q.eval x⁻¹) =ᶠ[atTop] fun _=>1 := by
    filter_upwards [h,eventually_atTop_not_isRoot ne] with x hx q
    change P.eval x≠0 at q
    rw [eval_pow,eval_X,div_mul_eq_mul_div,←hx,div_self q]
  have u:=tendsto_nhds_unique (f.congr' z) tendsto_const_nhds
  simp at u

def Rate (d : Seed ℝ) (n k : ℕ) (a e u z : ℝ) :=
  output (d.change a e u z) n / a^k

def Index (flat : Prop) (n k : ℕ) := k=1 ∨ k=2 ∧ n%2=0 ∧ flat

lemma form {A E U Z : ℝ[X]} (f : Frame d flat) (hf : flat → U=0)
    (h : 4≤n) (i : Index flat n k) :
    ∃ Q : ℝ[X], ∀ t:ℝ, (A.eval t)≠0 →
      Rate d n k (A.eval t) (E.eval t) (U.eval t) (Z.eval t)=E.eval t^3*Q.eval t := by
  let r:=d.map (Bi.base (R:=ℝ[X]) |>.comp C)
  let u:= (Bi.base (R:=ℝ[X])) U
  let z:= (Bi.base (R:=ℝ[X])) Z
  let s:=r.change Bi.A Bi.E u z
  have q : Frame r flat:=f.map _
  have b : flat → u=0:=fun a=>by simp [u,hf a]
  have g : k=1 ∨ k=2 ∧ n%2=0 ∧ s.U=0:=by
    rcases i with y|⟨y,j,l⟩
    · exact .inl y
    exact .inr ⟨y,j,by simp [s,Seed.change,q.slide l]⟩
  obtain ⟨w,rw⟩:=factors (q.order Bi.A Bi.E u z b) rfl h k g
  let T:=Bi.subst (RingHom.id ℝ[X]) A E
  refine ⟨T w,fun t ht=>?_⟩
  let J := (evalRingHom t).comp T
  have v : J.comp (Bi.base.comp C)=RingHom.id ℝ := by
    ext x
    simp [J,T,Bi.sub_base]
  have y : r.map J=d:=by
    rw [show r=d.map (Bi.base.comp C) from rfl,Seed.map_comp,v,Seed.map_id]
  have z₁ := congrArg J rw
  rw [map_output,Seed.change_map,y] at z₁
  simp only [map_mul,map_pow,J,T,RingHom.comp_apply,Bi.sub_E,Bi.sub_A,u,z,
    Bi.sub_base, RingHom.id_apply,coe_evalRingHom] at z₁
  rw [Rate,z₁]
  change _ / _=E.eval t^3*eval t ((Bi.subst (RingHom.id ℝ[X]) A E) w)
  field_simp

end LinePath
