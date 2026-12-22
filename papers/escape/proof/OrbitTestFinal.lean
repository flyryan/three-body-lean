import OrbitTestPoint

/-! A finite in-plane derivative test on ordinary Newtonian families. -/
namespace Three.OrbitTest
noncomputable section
open Umbilic RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Rigidity Sphere _root_.Three.Dilation _root_.Three.Circle _root_.Three.FullNormal _root_.Three.AxesPlane RealPhase.Fibre RealPhase.Data.Frame MvPolynomial
variable {E : Type} [Field E] {m : Data} {S : Set Snapshot} {h : ℝ} {ℓ : V ℝ}
  {φ : Phase →+* E} {ψ : R →+* E} {p f : R} {D : R → R}


variable (s : S ⊆ m.shell h ℓ)
    (q : (cartEquations S).IsPrime) (v : m.Persists S) (j : ∃ r∈S, area r≠0)
    (b : ¬m.isosceles S) (d : (cartEquations S).height=(positionEquations S).height+5)
include s q v j b d

theorem test (f₀ : f≠0) :
    ∃ n : ℕ, n≤f.totalDegree ∧ turn^[n] f∉positionEquations S := by
  obtain ⟨U,k,y⟩ := Jacobi.generic (W:=relative '' S) ((same_prime s).mp q)
  have w : Ruler.At m h ℓ S (germAt U) := ⟨s,k⟩
  have t (i) : 0<germAt U (rootVar i) := y _ (Jacobi.pos_root w.valid i)
  exact generic w q v j b d t (Jacobi.germ_roots U) f₀

theorem real (f₀ : f≠0) (u : p∉positionEquations S) :
    ∃ n : ℕ, n≤f.totalDegree ∧ ∃ r∈S, eval r.1.pair p≠0 ∧
      eval r.1.pair (turn^[n] f)≠0 := by
  obtain ⟨n,i,z⟩ := test s q v j b d f₀
  refine ⟨n,i,?_⟩
  by_contra! e
  apply (Tilt.pos_prime s q).mul_notMem u z
  intro r k
  rw [map_mul]
  by_cases a : eval r.1.pair p=0
  · rw [a,zero_mul]
  rw [e r k a,mul_zero]

theorem first (u : positionEquations S=Ideal.span {p}) : turn p∉positionEquations S := by
  obtain ⟨U,k,y⟩ := Jacobi.generic (W:=relative '' S) ((same_prime s).mp q)
  have w : Ruler.At m h ℓ S (germAt U) := ⟨s,k⟩
  have t (i) : 0<germAt U (rootVar i) := y _ (Jacobi.pos_root w.valid i)
  exact mt (kernel w _).mpr (generator w q v j b d t (Jacobi.germ_roots U) u)

end
end Three.OrbitTest
