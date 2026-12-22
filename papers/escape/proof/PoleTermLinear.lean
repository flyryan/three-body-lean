import RealPoleFinal

/-! Local readings respect linear combinations. -/
namespace Three.PoleTerm
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineConjugates ExitPulse ExitLift LineAdjoin Locked Filter Topology RealPole
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {P : LineValue.Point K E} {s t x y : E} {D : E → E} {i : K →+* E} {j : FieldOf K →+* E}
  {k : ℝ →+* K} {a b c h u v w : ℝ} {f g : ℝ → ℝ} 


lemma plus (l : Test h f a) (r : Test h g b) : Test h (fun t=>f t+g t) (a+b) := by
  intro K E _ _ _ _ B
  obtain ⟨x,k,w⟩:=l B
  obtain ⟨y,m,v⟩:=r B
  refine ⟨x+y,?_,by rw [map_add]; exact w.add v B.law⟩
  rw [map_add,k,m,←map_add]
  rfl

lemma minus (l : Test h f a) (r : Test h g b) : Test h (fun t=>f t-g t) (a-b) := by
  intro K E _ _ _ _ B
  obtain ⟨x,k,w⟩:=l B
  obtain ⟨y,m,v⟩:=r B
  refine ⟨x-y,?_,by rw [map_sub]; exact w.sub v B.law⟩
  rw [map_sub,k,m,←map_sub]
  rfl

lemma times (c : ℝ) (l : Test h f a) : Test h (fun t=>c*f t) (c*a) := by
  intro K E _ _ _ _ B
  obtain ⟨x,k,w⟩:=l B
  refine ⟨B.pt.i (B.real c)*x,?_,?_⟩
  · rw [map_mul,B.lifting,k,←map_mul]
    rfl
  rw [map_mul]
  exact w.scale _ B.law (B.fixed _)

lemma add_right (l : Test h f a) (r : Test h g 0) :
    Test h (fun t=>f t+g t) a := by
  have k : Test h (fun t=>f t+g t) (a+0):=plus l r
  rwa [add_zero] at k

lemma add_left (l : Test h f 0) (r : Test h g b) :
    Test h (fun t=>f t+g t) b := by
  have k : Test h (fun t=>f t+g t) (0+b):=plus l r
  rwa [zero_add] at k

end
end Three.PoleTerm
