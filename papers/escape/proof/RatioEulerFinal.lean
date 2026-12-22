import RatioEulerTransfer

/-! A one-state Euler test for the only possible shape. -/
namespace Three.RatioEuler
noncomputable section
open Three RealPhase RealPhase.Data RealPhase.Data.Restriction Axial RealPhase.Data.Trace RatioVertex RatioTrace Ruler 
variable {A : Type} [CommRing A] {E : Type} [Field E] {φ : Phase →+* E} {D : E → E}
  {m : Data} {t : Edge} {S : Set Snapshot} {r : Snapshot} {h : ℝ} {ℓ : V ℝ} {a : ℝ} {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {n : V ℝ}


lemma common (b : ∀ r∈S,m.Valid r) (q : (equationsOf S).IsPrime)
    (g : Ruler.Straight S) (ha : 0<a) (n : a≠1)
    (u : ∀ r∈S, shape t a r) : LineShape.SingleShape S := by
  obtain ⟨U,k,_⟩:=Jacobi.generic (W:=relative '' S) q
  obtain ⟨d,hd,f⟩:=sign b k g u
  have e : d≠1 := by
    rcases hd with rfl|rfl
    · exact n
    linarith
  exact ⟨directed t d,fun _ i=>direction e (read b k f _ i)⟩

theorem ordinary (c : m.CartesianMotion I p v) (u : s∈I)
    (ha : 0<a) (n : a≠1) (g : ∀ t'∈I,shape t a (p t',v t'))
    (j : ∀ t'∈I,RatioTrace.flat (p t',v t')) :
    LineLaunch.test m (p s,v s) := by
  apply (LineLaunch.on_motion c u).mpr
  have q : (equationsOf (arc I p v)).IsPrime:=by rw [exact_ideal c u];exact Trace.prime _ _
  refine common (Trace.valid c) q ?_ ha n (t:=t) ?_
  · rintro _ ⟨t',i,rfl⟩
    exact RatioTrace.ordinary c u ha n g j t' i
  · rintro _ ⟨t',i,rfl⟩
    exact g t' i

theorem plane (c : m.CartesianMotion I p v) (u : s∈I)
    (b : n≠0) (z : RealPhase.Data.Frame.inPlane n (p s,v s))
    (ha : 0<a) (e : a≠1) (g : ∀ t'∈I,shape t a (p t',v t')) :
    LineLaunch.test m (p s,v s) :=
  ordinary c u ha e g (RatioPlane.through c u b z)

end
end Three.RatioEuler
