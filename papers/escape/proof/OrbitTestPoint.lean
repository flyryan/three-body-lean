import OrbitTestTurn

/-! A nonvanishing test on generators at an ordered generic point. -/
namespace Three.OrbitTest
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.FullNormal _root_.Three.AxesPlane RealPhase.Fibre RealPhase.Data.Frame MvPolynomial
variable {E : Type} [Field E] {m : Data} {S : Set Snapshot} {h : ℝ} {ℓ : V ℝ}
  {φ : Phase →+* E} {ψ : R →+* E} {p f : R} {D : R → R}


lemma kernel (w : Ruler.At m h ℓ S φ) (p : R) :
    (φ.comp embedQ) p=0 ↔ p∈positionEquations S := by
  rw [Tilt.proj_eq w.valid,←w.kernel]
  exact Iff.rfl

section
variable [LinearOrder E] [IsStrictOrderedRing E] (w : Ruler.At m h ℓ S φ)
    (q : (cartEquations S).IsPrime) (v : m.Persists S) (j : ∃ r∈S, area r≠0)
    (b : ¬m.isosceles S) (d : (cartEquations S).height=(positionEquations S).height+5)
    (u : ∀ i, 0<φ (rootVar i)) (r : Roots E)
include w q v j b d u r

theorem generator (e : positionEquations S=Ideal.span {p}) :
    (φ.comp embedQ) (turn p)≠0 := by
  obtain ⟨F,Z,N,y,_⟩ := FullNormal.physical w q v j b d u
  obtain ⟨o,i,a,k⟩ := normalize r (Q:=φ ∘ position) y.triangle
  rw [at_position,Ne,←FullNormal.tangent w e]
  intro z
  apply RotationGap.physical w q v j b d u i
  rw [k]
  exact z.scale a

theorem generic (f₀ : f≠0) :
    ∃ n : ℕ, n≤f.totalDegree ∧ turn^[n] f∉positionEquations S := by
  have h₁ := (PlaneRank.classify w.level q v j b d).2.2.2.2.2.1
  have := Tilt.pos_prime w.level q
  obtain ⟨p,e⟩ := (UniqueFactorizationMonoid.isPrincipal_of_height_eq_one h₁).principal
  change positionEquations S=Ideal.span {p} at e
  have z (t : R) : (φ.comp embedQ) t=0 ↔ p∣t := by
    rw [kernel w,e,Ideal.mem_span_singleton]
  obtain ⟨n,i,k⟩ := finite (D:=turn) (deriv_law _) z
    (generator w q v j b d u r e) (derivVec_C _) f₀
  exact ⟨n,i,mt (kernel w _).mpr k⟩
end

end
end Three.OrbitTest
