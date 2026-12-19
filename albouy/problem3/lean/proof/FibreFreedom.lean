import FibreSite

/-! Verification of the planar position hypotheses from a horizontal
spatial prime. All four prescribed changes occur within the fixed plane. -/
namespace Three.RealPhase.Fibre.Mix.Fits
noncomputable section
variable {E : Type} [Field E] [CharZero E] {g : Mix E} {m : Data} {A : Axes E}
  {φ : Phase →+* E} {Z : E → E} (h : ℝ)
  (k : g.Fits m (scalar φ)) (s : Aligned A (first φ) (second φ))
include k s

theorem parametric (w : Horizontal (RingHom.ker φ)) :
    Parametric (g.site A m h φ) (A.base (scalar φ)) := by
  refine ⟨k.shape h s,k.constants h,g.site_nr _ _ _ _,?_⟩
  intro a b c d
  let u := A.lift a c
  let v := A.lift b d
  obtain ⟨D,l,t,x,y⟩ := vary w (g.a • u) (g.c • u+g.b • v)
  have e := s.fixed l (by rw [x,dot_mul,A.n_lift,mul_zero])
    (by rw [y,dot_add,dot_mul,dot_mul,A.n_lift,A.n_lift,mul_zero,mul_zero,zero_add])
  obtain ⟨r,q⟩ := (k.constant t).differentiate l (first φ) (second φ)
  have i := g.undo x y
  have j := r.trans i.1
  have o := q.trans i.2
  refine ⟨D,l,(A.base_fixed l).mpr ⟨t,e⟩,?_,?_,?_,?_⟩
  · simp only [site];rw [e.dplus l,j];exact (A.project a c).1
  · simp only [site];rw [e.dplus l,o];exact (A.project b d).1
  · simp only [site];rw [e.dminus l,j];exact (A.project a c).2
  · simp only [site];rw [e.dminus l,o];exact (A.project b d).2

theorem position (z : Law Z) :
    Fixes φ Z ↔ (∀ a∈A.base (scalar φ), Z a=0) ∧
      Z (g.site A m h φ).x=0 ∧ Z (g.site A m h φ).r=0 ∧
      Z (g.site A m h φ).y=0 ∧ Z (g.site A m h φ).d=0 := by
  rw [fixes_pair z,A.base_fixed z]
  constructor
  · rintro ⟨t,x,y⟩
    have e := s.fixed z (by rw [x,dot_zero]) (by rw [y,dot_zero])
    exact ⟨⟨t,e⟩,((k.constant t).pair e z s.nx s.ny).mpr ⟨x,y⟩⟩
  · rintro ⟨⟨t,e⟩,b⟩
    exact ⟨t,((k.constant t).pair e z s.nx s.ny).mp b⟩

end
end Three.RealPhase.Fibre.Mix.Fits
