import IsoPencilMotion

/-! Two different transverse slopes allow only a zero common altitude. -/
namespace Three.IsoPencil
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial LineLaunch IsoSample IsoDegrees
variable {m : Data} {h t u : ℝ} {r b : Snapshot} {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ}


lemma midpoint (m : Data) (h : ℝ) : Axial.H .x (start m h).pair=0 := by
  funext i
  fin_cases i <;> norm_num [Axial.H,sides,start,Triple.pair,pack]

lemma motion (m : Data) (h t : ℝ) :
    let Y := Axial.H .x (speed m h t).pair
    Y 0=0 ∧ Y 2=t*Y 1 ∧ 0<Y 1 := by
  have a:=m.h₁
  have b:=m.h₃
  have c:=moving m h t
  dsimp only
  refine ⟨?_,?_,?_⟩
  · norm_num [Axial.H,sides,speed,Triple.pair,pack]
  · norm_num [Axial.H,sides,speed,Triple.pair,pack]
    ring
  norm_num [Axial.H,sides,speed,Triple.pair,pack]
  positivity

lemma constraint {W T : V ℝ} (d : IsoHull.ref .x (launch m h t) W T) :
    T 0=0 ∧ T 2=t*T 1 := by
  rcases d.2 with ⟨k,e⟩|⟨k,e⟩
  · change T=k • Axial.H .x (start m h).pair at e
    rw [e,midpoint,smul_zero]
    simp
  obtain ⟨a,b,_⟩:=motion m h t
  change T=k • Axial.H .x (speed m h t).pair at e
  simp only [e,Pi.smul_apply,smul_eq_mul,a,b,mul_zero]
  exact ⟨trivial,by ring⟩

lemma transverse {W T : V ℝ} (ne : t≠u) (d : IsoHull.ref .x (launch m h t) W T)
    (e : IsoHull.ref .x (launch m h u) W T) : T=0 := by
  obtain ⟨a,b⟩:=constraint d
  obtain ⟨_,c⟩:=constraint e
  have f : T 1=0:=by
    by_contra y
    exact ne (mul_right_cancel₀ y (b.symm.trans c))
  funext i
  fin_cases i <;> simp [a,b,f]

end
end Three.IsoPencil
