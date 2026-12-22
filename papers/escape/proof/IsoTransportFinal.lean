import IsoTransportRadial

/-! From matching rational coordinates to the velocity transport law. -/
namespace Three.IsoTransport
noncomputable section
open ZPlane LogPole LinePole IsoRatio IsoConic
variable {E L : Type*} [Field E] [Field L] [CharZero L] {ρ : E →+* L} {D Z : E → E}
  {F : L → L} {z p q X h : L} {A H : E}


variable {c : ℝ →+* L} {e : ℝ} {x y u v R α γ I k j T : L}

theorem rates (m : Motion c e F x y u v R α γ) (t : F I=0) :
    F (up I x y) = 2*vel I u v ∧ F (down I x y) = 2*bar I u v := by
  unfold up vel bar down
  simp only [up,m.law.add,m.law.sub,prodD m.law,t,m.left,m.right]
  constructor <;> ring

theorem motion (m : Motion c e F x y u v R α γ) (w : area x y u v≠0)
    (b : IsoConic.Cover I k j x y (x*R) T) (t : F I=0)
    (read : ρ A = IsoConic.A k j T)
    (image : ρ H=vel I u v*bar I u v)
    (hom : ρ (Z H)=IsoPositions.energy α (c e) x R u v/2-vel I u v*bar I u v)
    (coeff : ∀ a, scaled F (down I x y) (bar I u v) (ρ (D A)) (ρ a)
      = ρ (IsoResidue.along D Z A a)+vel I u v/bar I u v*ρ (D a)) :
    LineMinimal.Transport ρ D (IsoResidue.along D Z A)
      (scaled F (down I x y) (bar I u v) (ρ (D A))) (vel I u v/bar I u v) H := by
  obtain ⟨a,d⟩ := speeds b.sq (IsoNull.velocity m w)
  apply transport m.law coeff image a d _ hom
  · rw [read]
    exact physical m b t
  · rw [read,←show up I x y/down I x y=IsoConic.A k j T from by
      rw [b.upper,mul_div_cancel_left₀ _ b.nz]]
    exact difference b.sq w (IsoNull.position m w) (IsoNull.velocity m w)

end
end Three.IsoTransport
