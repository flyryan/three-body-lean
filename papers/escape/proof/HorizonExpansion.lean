import DivisorFinal

/-! Powers of a coordinate with coefficients independent of its reciprocal. -/
namespace Three.Horizon
noncomputable section
open ZPlane ZPlane.Body Charted Divisor SquareClasses MvPolynomial
variable {k K : Type*} [Field k] [Field K] {ι : k →+* K} {v : Fin 4 → K}
    {P : Body K} {p : MvPolynomial (Fin 4) k} {R T : Subring K} {x y z u : K}
    {i j : Fin 3} {D : K → K}
variable {H : Subring K} {a b : K} {m n : ℕ}


def expansion (H : Subring K) (x : K) : ℕ → K → Prop
  | 0, y => y∈H
  | n+1,y => ∃ c∈H, ∃ z, expansion H x n z ∧ y=c+x*z

lemma extend (p : expansion H x n y) : expansion H x (n+1) y := by
  induction n generalizing y with
  | zero => exact ⟨y,p,0,H.zero_mem,by ring⟩
  | succ n ih =>
    obtain ⟨c,h,z,k,l⟩ := p
    exact ⟨c,h,z,ih k,l⟩

lemma extend_to (p : expansion H x n y) (a : n≤m) : expansion H x m y := by
  induction a with
  | refl => exact p
  | step _ ih => exact extend ih

lemma plus (p : expansion H x n y) (q : expansion H x n z) : expansion H x n (y+z) := by
  induction n generalizing y z with
  | zero => exact H.add_mem p q
  | succ n ih =>
    obtain ⟨c,h,u,k,rfl⟩ := p
    obtain ⟨d,g,v,l,rfl⟩ := q
    exact ⟨_,H.add_mem h g,_,ih k l,by ring⟩

lemma times (p : expansion H x n y) (h : z∈H) : expansion H x n (y*z) := by
  induction n generalizing y with
  | zero => exact H.mul_mem p h
  | succ n ih =>
    obtain ⟨c,e,u,k,rfl⟩ := p
    exact ⟨_,H.mul_mem e h,_,ih k,by ring⟩

end
end Three.Horizon
