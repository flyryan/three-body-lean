import FrameLawAxes

/-! The derivative identities follow from the commutators on P. -/
namespace Three.FrameLaw
noncomputable section
open Umbilic
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {g : ℝ →+* K} {x C s c z r a b w : K} {X Y T D : K → K}
  {Q t P B : Idx → K}

variable (u : Axes g Q t P B x C s c z r X Y T)
include u

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma slopes :
    (x+1)*Y C=3*x*(C*s-z) ∧ X C=x*(C^2+3*c-4) := by
  have e := u.free (3*x*(C*s-z)-(x+1)*Y C) (X C-x*(C^2+3*c-4))
  suffices v : ∀ i, (3*x*(C*s-z)-(x+1)*Y C)*P i+(X C-x*(C^2+3*c-4))*B i=0 from
    ⟨(sub_eq_zero.mp (e v).1).symm,sub_eq_zero.mp (e v).2⟩
  intro i
  have h := xy u (u.bp.at_mem i)
  rw [bracket,u.xp,u.yp] at h
  simp only [u.dx.law.add,u.dx.law.sub,u.dx.law.neg,prodD u.dx.law,
    u.dy.law.add,u.dy.law.one,u.dy.law.neg,prodD u.dy.law] at h
  simp only [u.yp,u.xp,u.tp,u.xb,u.yb,u.xt,u.yq,u.xx,u.yx,u.xs,u.ys] at h
  linear_combination h

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma left_pair :
    X z=C*(x-1)*z+(x+1)*T C+c*s ∧ X c=r-C*c-s*z := by
  have e := u.free (C*(x-1)*z+(x+1)*T C+c*s-X z) (r-C*c-s*z-X c)
  suffices v : ∀ i, (C*(x-1)*z+(x+1)*T C+c*s-X z)*P i+(r-C*c-s*z-X c)*B i=0 from
    ⟨(sub_eq_zero.mp (e v).1).symm,(sub_eq_zero.mp (e v).2).symm⟩
  intro i
  have h := tx u (u.bp.at_mem i)
  rw [bracket,u.xp,u.tp] at h
  simp only [u.dx.law.add,u.dx.law.sub,u.dx.law.one,prodD u.dx.law,
    u.dt.law.add,u.dt.law.one,u.dt.law.neg,prodD u.dt.law] at h
  simp only [u.yp,u.xp,u.tp,u.xb,u.tb,u.tq,u.tx,u.ts,u.xs] at h
  linear_combination h

omit [LinearOrder K] [IsStrictOrderedRing K] in
lemma right_pair :
    Y z=C*c*(x+1)-r+s*z ∧ Y c=T C-C*z+c*s := by
  have e := u.free (C*c*(x+1)-r+s*z-Y z) (T C-C*z+c*s-Y c)
  suffices v : ∀ i, (C*c*(x+1)-r+s*z-Y z)*P i+(T C-C*z+c*s-Y c)*B i=0 from
    ⟨(sub_eq_zero.mp (e v).1).symm,(sub_eq_zero.mp (e v).2).symm⟩
  intro i
  have h := ty u (u.bp.at_mem i)
  rw [bracket,u.yp,u.tp] at h
  simp only [u.dy.law.add,u.dy.law.sub,u.dy.law.one,prodD u.dy.law,
    u.dt.law.add,u.dt.law.sub,u.dt.law.neg,prodD u.dt.law] at h
  simp only [u.yp,u.xp,u.tp,u.yb,u.tb,u.tt,u.tx,u.ts,u.ys] at h
  linear_combination h

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem chart : FrameScale.Chart (base g Q) x C s c z r X Y T := by
  obtain ⟨v,j⟩ := slopes u
  obtain ⟨m,n⟩ := left_pair u
  obtain ⟨d,e⟩ := right_pair u
  exact ⟨u.dx.law,u.dy.law,u.dt.law,u.xx,u.yx,u.tx,u.xs,u.ys,u.ts,j,v,n,e,m,d,
    u.bx,u.bC,u.bs,u.bc,u.bz,u.br,fun _ => xy u,fun _ => tx u,fun _ => ty u⟩

theorem reduced (p : 0<x) :
    z=C*s ∧ r=C*(c+s^2) ∧ ((s=0 ∧ c=0) ∨ (s≠0 ∧ c=1)) :=
  FrameScale.reduced (chart u) p

end
end Three.FrameLaw
