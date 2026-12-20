import LineOrderedMass

/-! Recover the physical metric for all choices of adjacent gaps. -/
namespace Three.LineOrdered
noncomputable section
open RealPhase RealPhase.Fibre Umbilic Collinear LineReal LineFlex LineOrder ComplexConjugate
variable {E : Type} [Field E] {ι : ℝ →+* E} {g : Mix E} {f : Mix ℝ} {σ : Edge → ℝ}
  {i j k : I} {m : Data} {a w : ℂ} {p q r : ℝ}


theorem unit_norm (t : Scaled f m) (s : Signed σ) (i : I) :
    product m * dot (normal f σ i) (normal f σ i) =
      Umbilic.total (charge m) - charge m i := by
  rw [←lengths t]
  simp only [dot,normal]
  rw [show ∀ z d : ℝ, d*z*(d*z)=(d*d)*(z*z) from fun z d => by ring,
    show ∀ z d : ℝ, d*z*(d*z)=(d*d)*(z*z) from fun z d => by ring,
    square_sign s,one_mul,one_mul]

structure Metric (a w : ℂ) (p q r M : ℝ) : Prop where
  pos : 0<M
  left : M*dot a a=q+r
  right : M*dot w w=p+r
  mixed : M*dot a w= -r

include ι in
theorem metric (t : Scaled f m) (s : Signed σ) (b : Route f σ E i j k) :
    Metric (normal f σ i) (normal f σ j) (charge m i) (charge m j) (charge m k)
      (product m) := by
  have h : Umbilic.total (charge m)=charge m i+charge m j+charge m k := by
    apply ι.injective
    simpa only [Umbilic.total,map_add] using b.perm (fun z => ι (charge m z))
  refine ⟨pos m,?_,?_,?_⟩
  · rw [unit_norm t s,h];ring
  · rw [unit_norm t s,h];ring
  have e : ∀ a w, dot (a+w) (a+w)=dot a a+dot w w+2*dot a w := by
    intro a w
    simp only [dot,Complex.add_re,Complex.add_im]
    ring
  have l := unit_norm t s k
  rw [b.ordered,e,mul_add,mul_add,unit_norm t s,unit_norm t s,h] at l
  linear_combination l/2

end
end Three.LineOrdered
