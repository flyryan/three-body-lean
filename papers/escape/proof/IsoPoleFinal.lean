import IsoPoleSite

/-! A finite differential neighborhood above w=0 for a reciprocal Riccati variable and the transverse linear system. -/
namespace Three.IsoPole
noncomputable section
open ZPlane Polynomial
variable {E : Type*} [Field E] {D : E → E} {x y z w v c : E} {A : Subring E}


structure Site (D : E → E) (w : E) where
  R : Subring E
  steady : LogPole.Stable R D
  constants : ∀ t,D t=0 → t∈R
  coordinate : w∈R
  Q : Ideal R
  maximal : Q.IsMaximal
  zero : (⟨w,coordinate⟩ : R)∈Q

theorem location_of [CharZero E] (d : Law D) (k : D c=0)
    (e : D w=1-c*w^2) (j : D w≠0) (f : D v=c-v^2) (h : w*v=1)
    (y₁ : D y=x) (x₁ : D x= -y) (z₁ : D z=w*(y-c*z)) :
    ∃ P : Site D w,x∈P.R ∧ y∈P.R ∧ z∈P.R := by
  let r:=regular_w d k e
  obtain ⟨Q,g,i⟩:=location d k e j f h
  obtain ⟨s,t,b⟩:=triple d r (here d w) (fixed d w k) y₁ x₁ z₁
  exact ⟨⟨finitePart d r,regular_finite d r,fun a u=>base d r (fixed d w u),
    base d r (here d w),Q,g,i⟩,t,s,b⟩

def Site.into (P : Site D w) (d : Law D) : LineFlex.constants d →+* P.R :=
  (LineFlex.constants d).subtype.codRestrict _ (fun a=>P.constants _ a.property)

theorem Site.characteristic [CharZero E] (P : Site D w) (d : Law D)
    {F : Type*} [CommRing F] [Nontrivial F] (ψ : P.R →+* F) : CharZero F := by
  let j:=ψ.comp (P.into d)
  refine ⟨fun a b e=>?_⟩
  have g : j (a:LineFlex.constants d)=j (b:LineFlex.constants d):=by
    rw [map_natCast,map_natCast,e]
  exact Nat.cast_injective (R:=LineFlex.constants d) (j.injective g)

theorem Site.survives (P : Site D w) (d : Law D)
    {F : Type*} [CommRing F] [Nontrivial F] (ψ : P.R →+* F)
    (a : P.R) (u : D a=0) (j : a.val≠0) : ψ a≠0 := by
  exact (map_ne_zero_iff (ψ.comp (P.into d)) (ψ.comp (P.into d)).injective).mpr
    (show (⟨a.val,u⟩ : LineFlex.constants d)≠0 from fun h=>j (congrArg Subtype.val h))

end
end Three.IsoPole
