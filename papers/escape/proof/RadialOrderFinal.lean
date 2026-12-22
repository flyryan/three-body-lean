import RadialOrderMultiplier

/-! Every proposed polynomial with nonzero radial restriction must satisfy the signed-term test. -/
namespace Three.RadialOrder
noncomputable section
open ZPlane ZPlane.Body Charted Polynomial ZPlane.UV
variable {K E : Type*} [Field K] [Field E] [CharZero K]
    {k : Type*} [Field k] {ι : k →+* K} {P : Body K} {φ : K[X] →+* E} {q : Coordinates E}
    {D : UV K → UV K} {w : K} (h : P.PlanarChart ι.range φ q) (d : Newton P ι.range w D)
include h d


theorem reduction {p : UV K} (st : p∣D p) (nz : radial P.x P.r p≠0)
    (pos : 0<(sky φ q.t p).natDegree) :
    let W := P.map (φ.comp C)
    ∃ (m n : ℕ) (e : K) (g y k : E), 2*m≤n ∧ 2≤n ∧
      Divisor.Coefficient P ι.range e ∧
      g∈φ.range ∧ y∈φ.range ∧ k∈φ.range ∧ g≠0 ∧
      Oblique.Leading W q (φ (C w)) ((m:E)*(2*(q.c*W.bend q)-W.rate q))
        (φ (C e)) (n:E) g y k := by
  intro W
  obtain ⟨f,r,a,b,l,t⟩ := Oblique.normalize h d nz pos st
  obtain ⟨m,e,u,v⟩ := multiplier h d b a t
  rw [u] at a
  obtain ⟨g,y,k,hg,hy,hk,ng,j⟩ := Oblique.equations h d a l
  have cf : Divisor.Coefficient P ι.range e :=
    ⟨D,w,f,_,d,fun z => b (by rw [z,map_zero]),a⟩
  refine ⟨m,_,e,g,y,k,v,l,cf,hg,hy,hk,ng,?_⟩
  have c : φ (C ((m:K)*P.torque))=(m:E)*(2*(q.c*W.bend q)-W.rate q) := by
    change (φ.comp C) _=_
    rw [map_mul,map_natCast,h.torque]
  rw [c] at j
  exact j

end
end Three.RadialOrder
