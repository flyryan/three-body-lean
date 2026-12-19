import TransformClassical

/-! A nonzero energy level, a prescribed nonzero component of angular
momentum, or a nonzero squared magnitude all cut the scaling direction. -/
namespace Three.RealPhase.Data
noncomputable section
open MvPolynomial Symmetry

lemma null_law : Law (0 : ℝ → ℝ) := by constructor <;> intros <;> simp
lemma pure (m : Data) {s t : ℝ} (e : s+2*t=0) : m.Parameters 0 0 s t := by
  refine ⟨null_law,?_,?_,?_,?_⟩ <;> simp [Rate,e]

structure Dilation (m : Data) (D : Phase → Phase) : Prop where
  change : m.Change D
  const (a) : D (sc a)=0
  pos (i) : D (position i)=2*position i
  vel (i) : D (velocity i)= -velocity i
  length (e) : D (rootVar e)=2*rootVar e
  energy : D m.H= -(2*m.H)
  angular (i) : D (m.L i)=m.L i
  square : D m.S=2*m.S
  product : D (m.H*m.S)=0

theorem scaling (m : Data) : ∃ D, m.Dilation D := by
  obtain ⟨D,k⟩ := Transformation.exists_action (m.pure (s:=2) (t:= -1) (by norm_num)) 0
  have zero : (sc ∘ (0:V ℝ))=0 := funext fun _ => map_zero sc
  have p (e) (i) : D (edgeP e i)=2*edgeP e i := by
    have a := k.action.moves_q e
    rw [Moves,turn,map_ofNat,zero,zero_cross,add_zero] at a
    exact congrFun a i
  have v (e) (i) : D (edgeV e i)= -edgeV e i := by
    have a := k.action.moves_v e
    rw [Moves,turn,map_neg,map_one,zero,zero_cross,add_zero,neg_one_smul] at a
    exact congrFun a i
  refine ⟨D,k.change,fun a => (k.action.real a).trans (map_zero _),?_,?_,?_,?_,?_,?_,?_⟩
  · rintro (i|i)
    · exact p .x i
    · exact p .y i
  · rintro (i|i)
    · exact v .x i
    · exact v .y i
  · intro e;rw [k.action.length,map_ofNat]
  · rw [k.H,show (0:ℝ)+2*(-1)= -2 by norm_num,map_neg,map_ofNat,neg_mul]
  · intro i
    have a := k.L
    rw [Moves,turn,show (0:ℝ)+2+ -1=1 by norm_num,map_one,zero,zero_cross,one_smul,add_zero] at a
    exact congrFun a i
  · rw [k.S,show (2:ℝ)*(0+2+ -1)=2 by norm_num,map_ofNat]
  · rw [k.HS,show (3:ℝ)*0+2*(2+2* -1)=0 by norm_num,map_zero,zero_mul]

section Test
variable {P J : Ideal Phase} {m : Data} {D : Phase → Phase}

lemma scalar_out (p : P.IsPrime) {r : ℝ} (h : r≠0) : sc r∉P := by
  intro b
  exact p.one_notMem (by
    have u := P.mul_mem_left (sc r⁻¹) b
    rwa [←map_mul,inv_mul_cancel₀ h,map_one] at u)

lemma level_out (p : P.IsPrime) {x : Phase} {r : ℝ} (h : r≠0)
    (a : x-sc r∈P) : x∉P := by
  intro v
  exact scalar_out p h (by simpa using P.sub_mem v a)

lemma twice_out (p : P.IsPrime) {x} (a : x∉P) : 2*x∉P := by
  have u := scalar_out p (by norm_num : (2:ℝ)≠0)
  rw [map_ofNat] at u
  exact p.mul_notMem u a

namespace Dilation
variable (d : m.Dilation D)
include d
lemma reciprocal (e) : D (invVar e)= -(2*invVar e) := by
  have h : Rate D 2 (rootVar e) := d.length e
  exact (h.inv d.change.law (inverses e)).trans (neg_mul _ _)

lemma frozen {E : Type} [Field E] (z : Test D J E) {r x} (a : x-sc r∈J) : z.z x=0 := by
  have h := z.kills _ a
  rwa [z.law.sub,z.fixed _ (d.const _),sub_zero] at h

lemma determine {E : Type} [Field E] [CharZero E] (z : Test D J E)
    (l : z.z (rootVar .x)=0) : ∀ f, z.z f=0 := by
  have n := ((root_unit .x).map z.φ).ne_zero
  have iv := inv_zero z.law l
  apply determined z.law (fun r => z.fixed _ (d.const r))
  · intro i
    have u := z.fixed (position i*invVar .x) (by
      rw [prodD d.change.law,d.pos,d.reciprocal];ring)
    rw [z.law.mul,iv,mul_zero,add_zero] at u
    exact (mul_eq_zero.mp u).resolve_right
      (right_ne_zero_of_mul (show z.φ (rootVar .x)*z.φ (invVar .x)≠0 by
        rw [←map_mul,inverses,map_one];exact one_ne_zero))
  · intro i
    by_cases b : z.φ (velocity i)=0
    · exact z.zero b
    have u := z.fixed ((velocity i*velocity i)*rootVar .x) (by
      rw [prodD d.change.law,prodD d.change.law,d.vel,d.length];ring)
    rw [z.law.mul,l,mul_zero,add_zero,z.law.mul,mul_comm (z.φ (velocity i)),←two_mul] at u
    exact (mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp u).resolve_right n)).resolve_left
      (by norm_num))).resolve_right b

lemma energy_cut {r} (a : m.H-sc r∈J) (n : m.H∉J) : Transverse D J := by
  intro E _ _ z
  apply d.determine z
  have u := z.fixed (m.H*rootVar .x) (by
    rw [prodD d.change.law,d.energy,d.length];ring)
  rw [z.law.mul,d.frozen z a,zero_mul,zero_add] at u
  exact (mul_eq_zero.mp u).resolve_left (fun h => n ((z.ker _).mp h))

lemma positive_cut {x : Phase} (h : D x=2*x) {r} (a : x-sc r∈J) (n : x∉J) :
    Transverse D J := by
  intro E _ _ z
  apply d.determine z
  have u := z.fixed (x*invVar .x) (by
    rw [prodD d.change.law,h,d.reciprocal];ring)
  rw [z.law.mul,d.frozen z a,zero_mul,zero_add] at u
  have v := (mul_eq_zero.mp u).resolve_left (fun e => n ((z.ker _).mp e))
  have k := congrArg z.z (inverses .x)
  rw [z.law.mul,v,mul_zero,add_zero,z.law.one] at k
  have j : z.φ (rootVar .x)*z.φ (invVar .x)≠0 := by
    rw [←map_mul,inverses,map_one];exact one_ne_zero
  exact (mul_eq_zero.mp k).resolve_right (right_ne_zero_of_mul j)
end Dilation
end Test
end
end Three.RealPhase.Data
