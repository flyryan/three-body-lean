import ShearPrimeQuadratic

/-! The shear derivation and its field of rational functions. -/
namespace Three.ShearPrime
noncomputable section
open Polynomial SquareClasses ZPlane
variable {E : Type} [Field E] [LinearOrder E] [IsStrictOrderedRing E]
  {p q r a b : E[X]} {x y v w : V E} {D : E → E} {d : Law D} {l h : E}


structure Along (D : E → E) (x y : V E) : Prop where
  law : Law D
  dx : D ∘ x=y
  dy : D ∘ y=0
  unit : y ⋆₃ y=1
  triangle : x ×₃ y≠0

def field (d : Law D) : Subfield E where
  toSubring := (track d).ratios
  inv_mem' := fun _ a => (track d).ratio_inv a

def Low (d : Law D) (l : E) (k : ℕ) :=
  ∃ P∈(track d).lines, P.natDegree≤k ∧ P.eval 0=l

variable (s : Along D x y)
include s

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma Along.shift : Along D (x+y) y := by
  refine ⟨s.law,?_,s.dy,s.unit,?_⟩
  · rw [dif_add s.law,s.dx,s.dy,add_zero]
  rw [sum_cross,cross_self,add_zero]
  exact s.triangle

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma Along.pos : qline x y∈(track s.law).lines :=
  qmem _ (fun i => congrFun s.dx i) (fun i => congrFun s.dy i)

omit [LinearOrder E] [IsStrictOrderedRing E] in
lemma Along.member : x ⋆₃ x∈field s.law := by
  have a := (track s.law).line_ratio s.pos
  rw [qzero] at a
  exact a

lemma Along.single : ¬Sq (field s.law).toSubring (x ⋆₃ x) := by
  rintro ⟨b,j,k⟩
  obtain ⟨r,t,n,e⟩ := (track s.law).square_on_line s.pos j ((qzero x y).trans k)
  have h := odd (prime s.triangle s.unit) (degree s.unit x) n (r:=1) (a:=r)
    (by rwa [mul_one])
  exact (prime s.triangle s.unit).not_isUnit (isUnit_of_dvd_one h)

lemma Along.twist (z : l≠0) (m : Low s.law l 2) :
    ¬Sq (field s.law).toSubring ((x ⋆₃ x)*((x+y) ⋆₃ (x+y))*l) := by
  rintro ⟨b,j,k⟩
  obtain ⟨P,h,r,e⟩ := m
  have a := (track s.law).lines.mul_mem ((track s.law).lines.mul_mem s.pos s.shift.pos) h
  obtain ⟨i,t,n,w⟩ := (track s.law).square_on_line a j
    (by rw [eval_mul,eval_mul,qzero,qzero,e,k])
  obtain ⟨y₁,y₂,y₃,y₄⟩ := pair s.triangle s.unit
  exact extra y₁ y₂ (degree s.unit _) (degree s.unit _) y₃ y₄ n
    (fun g => z (by rw [←e,g,eval_zero])) r w

end
end Three.ShearPrime
