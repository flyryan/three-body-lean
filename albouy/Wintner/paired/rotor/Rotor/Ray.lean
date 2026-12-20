module

public import Rotor.Signed

@[expose] public section
noncomputable section
namespace Rotor
open Set Filter Topology Tilt VelocityTriangle
open scoped Matrix
variable {ι : Type} {e : Fin 4 ≃ ι} {b : Bool} {m M : ι → ℝ}
  {q v : ℝ → Four.Row ι ℝ} {I : Set ℝ} {d f n X Y Z : V ℝ}
  {x y z r : Four.Row ι ℝ} {s t a w c h J : ℝ}

/-- One of the two perpendicular bisectors of the velocity triangle,
scaled to avoid any arbitrary choice of sign for the axis. -/
def axisVector (e : Fin 4 ≃ ι) (b : Bool) (r : Four.Row ι ℝ) :=
  if b then (r (e 2)-r (e 0))-(r (e 3)-r (e 0))
  else (r (e 2)-r (e 0))+(r (e 3)-r (e 0))

lemma Frame.unique (g : Frame e b r a w d f n) {a' w' : ℝ} {d' f' n' : V ℝ}
    (k : Frame e b r a' w' d' f' n') :
    a = a' ∧ w = w' ∧ d = d' ∧ f = f' ∧ n = n' := by
  have u (s t : ℝ) (x y : V ℝ) (ps : 0<s) (pt : 0<t) (px : x ⬝ᵥ x=1)
      (py : y ⬝ᵥ y=1) (i : (2*s) • x=(2*t) • y) : s=t ∧ x=y := by
    have l:=congrArg (fun z : V ℝ=>z ⬝ᵥ z) i
    simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul,px,py,mul_one] at l
    have h : (s-t)*(s+t)=0:=by linarith
    have j := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right (add_pos ps pt).ne')
    rw [←j] at i
    exact ⟨j,smul_right_injective _ (mul_ne_zero two_ne_zero ps.ne') i⟩
  obtain ⟨j,p⟩:=u _ _ _ _ g.axial k.axial g.basis.en k.basis.en
    (g.bisectors.1.symm.trans k.bisectors.1)
  obtain ⟨l,v⟩:=u _ _ _ _ g.speed k.speed g.basis.fn k.basis.fn
    (g.bisectors.2.symm.trans k.bisectors.2)
  exact ⟨j,l,p,v,by rw [←g.basis.top,←k.basis.top,p,v]⟩

lemma Frame.select (g : Frame e b r a w d f n) (hm : ∀ i,0<m i)
    (h : axisVector e b r ⨯₃ X = 0) (u : X ≠ 0) :
    ∃ J : ℝ, J≠0 ∧ (inertia m e b * J) • d = X := by
  rw [axisVector,g.bisectors.1,map_smul crossProduct,LinearMap.smul_apply] at h
  have c:=dot_parallel ((smul_eq_zero.mp h).resolve_left (mul_ne_zero two_ne_zero g.axial.ne'))
  rw [g.basis.en,one_smul] at c
  have nz:d ⬝ᵥ X≠0:=fun z=>u (by rw [c,z,zero_smul])
  have p:=(inertia_pos e b hm).ne'
  exact ⟨(d ⬝ᵥ X)/inertia m e b,div_ne_zero nz p,by rw [mul_div_cancel₀ _ p,←c]⟩

lemma Frame.only_one (g : Frame e b r a w d f n) (u : X≠0)
    (j : axisVector e b r ⨯₃ X=0) {t : Bool} (k : axisVector e t r ⨯₃ X=0) : b=t := by
  by_contra ne
  have t' : axisVector e t r=(2*w) • f := by
    rw [←g.bisectors.2,axisVector]
    cases b <;> cases t <;> simp_all only [Bool.false_eq_true,ite_false,ite_true,not_true_eq_false]
  rw [axisVector,g.bisectors.1,map_smul crossProduct,LinearMap.smul_apply] at j
  rw [t',map_smul crossProduct,LinearMap.smul_apply] at k
  have h:=dot_parallel ((smul_eq_zero.mp j).resolve_left (mul_ne_zero two_ne_zero g.axial.ne'))
  have l:=dot_parallel ((smul_eq_zero.mp k).resolve_left (mul_ne_zero two_ne_zero g.speed.ne'))
  rw [g.basis.en,one_smul] at h
  rw [g.basis.fn,one_smul] at l
  have o : d ⬝ᵥ X=0:=by rw [l,dotProduct_smul,g.basis.ef,smul_zero]
  exact u (by rw [h,o,zero_smul])

end Rotor
