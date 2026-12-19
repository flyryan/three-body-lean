import PlaneOrbit

/-! The c-coordinate derivative crosses a same-edge meeting divisor.
It suffices to compare the prime of degree two with three linears. -/
namespace Three.ZPlane.Body.PlanarChart
noncomputable section
open Polynomial
variable {K E : Type*} [Field K] [Field E] [CharZero K]
  {S : Subring K} {P : Body K} {φ : K[X] →+* E} {q : Coordinates E}
  (h : P.PlanarChart S φ q)
include h

omit [CharZero K] in
lemma geom : Geometry q (P.map (φ.comp C)).a (P.map (φ.comp C)).b
    (P.map (φ.comp C)).ρ (P.map (φ.comp C)).κ := by
  have g := h.model.good.map (φ.comp C)
  refine ⟨fun i => h.base _ (h.model.a i),fun i => h.base _ (h.model.b i),
    fun i => h.base _ (h.model.k i),g.nk,g.nr,?_,g.sa,g.sb,g.det 0 1 (by decide)⟩
  intro i
  simpa only [Body.q,Body.map,ξ,η,Function.comp_apply,RingHom.comp_apply,h.x,h.d,h.r,h.y]
    using g.sq i

omit [CharZero K] in
lemma disk (i) : φ (P.meet i i)=
    (q.jet 0 0).disk (φ (C (P.a i))) (φ (C (P.b i))) := by
  rw [meet_eval]
  simp only [collision,u,v,l,m,t,s,ξ,η,Body.map,Function.comp_apply,RingHom.comp_apply,
    h.x,h.d,h.r,h.y,h.z,Top.disk,Top.u,Top.v,Top.x,Top.y,Top.l,Top.m,Coordinates.jet]
  ring

omit [CharZero K] in
lemma crossing (i) :
    q.pc (φ (P.meet i i))=
      -(φ (C (P.a i)+C (P.b i)*X)*φ (C (P.b i)-C (P.a i)*X)*φ (C P.y+X*C P.d)) := by
  have a := h.base _ (h.model.a i) 0
  have b := h.base _ (h.model.b i) 0
  rw [h.disk,h.rs]
  simp only [Top.disk,Top.u,Top.v,Top.x,Top.y,Top.l,Top.m,Coordinates.jet,
    Coordinates.pc,map_add,map_mul,map_sub,h.z,(q.deriv 0).sub,(q.deriv 0).add,
    prodD (q.deriv 0),a,b]
  norm_num [Coordinates.c,Coordinates.t,Coordinates.d,Coordinates.s,Coordinates.z,q.axis]
  ring

lemma transverse (i) : Transverse φ q.pc
    ((q.jet 0 0).disk (φ (C (P.a i))) (φ (C (P.b i)))) := by
  obtain ⟨D,d,e⟩ := pull_law h.inj (q.deriv 0) (h.deriv 0)
  have p := h.model.meet_prime i i
  refine ⟨q.deriv 0,h.inj,D,d,e,P.meet i i,p,h.disk i,?_⟩
  have lin (a b : K) (n : a=0 → b≠0) : ¬P.meet i i∣C a+C b*X := by
    intro d
    have k : (C a+C b*X).natDegree≤1 := by
      apply (natDegree_add_le _ _).trans
      exact max_le (by simp) ((natDegree_mul_le).trans (by simp))
    have w : C a+C b*X≠0 := by
      intro v
      have a0 : a=0 := by simpa using congrArg (eval 0) v
      simp [a0,n a0] at v
    have l := natDegree_le_of_dvd d w
    rw [h.model.meet_degree] at l
    omega
  have left : ¬P.meet i i∣C (P.a i)+C (P.b i)*X :=
    lin _ _ fun a b => h.model.dot i i (by simp [dot,a,b])
  have right : ¬P.meet i i∣C (P.b i)-C (P.a i)*X := by
    simpa only [map_neg,neg_mul,sub_eq_add_neg] using lin (P.b i) (-P.a i)
      (fun b => neg_ne_zero.mpr (fun a => h.model.dot i i (by simp [dot,a,b])))
  have tail : ¬P.meet i i∣C P.y+X*C P.d := by
    rw [mul_comm X];exact lin _ _ (fun _ => h.model.good.dd)
  have dd : D (P.meet i i)=
      -((C (P.a i)+C (P.b i)*X)*(C (P.b i)-C (P.a i)*X)*(C P.y+X*C P.d)) := by
    apply h.inj
    rw [e,map_neg,map_mul,map_mul]
    exact h.crossing i
  rw [dd,dvd_neg]
  exact fun u => (p.dvd_or_dvd ((p.dvd_or_dvd u).resolve_right tail)).elim left right

lemma tests : Tests q φ (P.map (φ.comp C)).a (P.map (φ.comp C)).b
    (P.map (φ.comp C)).ρ (P.map (φ.comp C)).κ := by
  have n : 1+q.z^2≠0 := by
    have v : (1+X^2 : K[X])≠0 := by
      intro e
      simpa using congrArg (eval 0) e
    simpa only [map_add,map_one,map_pow,h.z] using (map_ne_zero_iff _ h.inj).mpr v
  refine ⟨h.geom,?_,?_,n,?_,?_,h.transverse,?_,fun _ => ⟨_,rfl⟩,?_⟩
  · simpa only [t,map,RingHom.comp_apply,h.r,h.z,h.x,add_sub_cancel_right] using h.clear.nt
  · simpa only [s,map,RingHom.comp_apply,h.y,h.z,h.d,sub_add_cancel] using h.clear.ns
  · rw [←h.z];exact h.clear.nl
  · rw [←h.z];exact h.clear.nm
  · intro i
    exact ⟨C ((P.κ i)⁻¹),map_inv₀ (φ.comp C) _⟩
  · exact ⟨C (2⁻¹),by rw [←RingHom.comp_apply,map_inv₀,map_ofNat]⟩

end
end Three.ZPlane.Body.PlanarChart
