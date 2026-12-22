import PhaseShapeFinal

/-! Two Newtonian axes with exactly one nonzero angular vector. The altitude is doubled. -/
namespace Three.PhaseScale
noncomputable section
open ZPlane LogPole LinePole IsoRatio PhaseAxis IsoPair
variable {E : Type} [Field E] [CharZero E] {F W D : E → E}
  {X U Y V₀ : V E} {x y u v d s r z a b k : E} {i : Fin 3}
  {α β γ P Q : E} {c : ℝ →+* E} {e : ℝ}
  {G m M : ℝ} [LinearOrder E] [IsStrictOrderedRing E]


structure Pair (c : ℝ →+* E) (G m M : ℝ) (F : E → E)
    (X Y U V₀ : V E) (x d : E) : Prop where
  law : Law F
  fixed : ∀ z,F (c z)=0
  gravity : 0<G
  twin : 0<m
  apex : 0<M
  nx : 0<x
  nd : 0<d
  ny : Y ⋆₃ Y≠0
  size : X ⋆₃ X=x^2
  span : Y ⋆₃ Y=width x d
  first : F ∘ X=U
  second : F ∘ Y=V₀
  force : F ∘ U=IsoPair.along c G m M x d • X
  other : F ∘ V₀=across c G m M d • Y
  choice : (X ×₃ U≠0 ∧ Y ×₃ V₀=0) ∨ (X ×₃ U=0 ∧ Y ×₃ V₀≠0)

variable (p : Pair c G m M F X Y U V₀ x d)
include p

omit [CharZero E] [IsStrictOrderedRing E] in
theorem Pair.base : Axis F X U x (F x) (IsoPair.along c G m M x d) :=
  ⟨p.law,p.nx.ne',p.size,p.first,p.force,rfl⟩

omit [CharZero E] [IsStrictOrderedRing E] in
theorem Pair.height_ne : Y≠0 := fun h=>p.ny (by rw [h,dot_zero])

omit [CharZero E] in
theorem Pair.shape_pos : 0<c (shape m M) :=
  Jacobi.positive c (div_pos (add_pos (mul_pos zero_lt_two p.twin) p.apex) p.apex)

end
end Three.PhaseScale
