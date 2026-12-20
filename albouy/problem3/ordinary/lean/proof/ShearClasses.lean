import ShearRoots

/-! Two opposite shears give all seven non-square tests in the intersection of their rational fields. -/
namespace Three.Shear
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction SquareClasses
variable {E : Type} [Field E] {D F : E → E} {x y : V E} {d : Law D}
  {B : Subring E} {i j k : E}


open ZPlane

def common (d : Law D) (f : Law F) := (track d).ratios ⊓ (track f).ratios

lemma field (d : Law D) (f : Law F) : FieldInside (common d f) :=
  fun a h n => ⟨a⁻¹,⟨(track d).ratio_inv h.1,(track f).ratio_inv h.2⟩,mul_inv_cancel₀ n⟩

lemma simple_excludes [CharZero E] (i : B ≤ (track d).ratios)
    {t a : E} (s : Simple d t a) : ¬Sq B a := by
  rintro ⟨b,h,j⟩
  exact s.odd ⟨b,i h,j⟩

lemma translated [CharZero E] [IsAlgClosed E] (d : Law D)
    (g : Good (x+y) y) (a : D ∘ x=y) (b : D ∘ y=0) :
    ∃ t, Simple d t ((x+y) ⋆₃ (x+y)) := by
  have z : D ∘ (x+y)=y := by
    funext i
    change D (x i+y i)=y i
    rw [d.add,show D (x i)=_ from congrFun a i,show D (y i)=0 from congrFun b i,add_zero]
  obtain ⟨t,u,_⟩ := mark d g z b
  exact ⟨t,u⟩

lemma seven [CharZero E] [IsAlgClosed E] (d : Law D) (f : Law F)
    (g : Good x y) (h : Good y x) (z : Good (x+y) y)
    (a : D ∘ x=y) (b : D ∘ y=0) (i : F ∘ x=0) (j : F ∘ y=x) :
    Seven (common d f) (x ⋆₃ x) (y ⋆₃ y) ((x+y) ⋆₃ (x+y)) := by
  obtain ⟨_,ax,ay,az⟩ := mark d g a b
  obtain ⟨_,byy,bx,bz⟩ := mark f h j i
  rw [add_comm y x] at bz
  obtain ⟨_,cz⟩ := translated d z a b
  have left : common d f ≤ (track d).ratios := inf_le_left
  have right : common d f ≤ (track f).ratios := inf_le_right
  refine ⟨⟨ax.ratio,bx.ratio⟩,⟨ay.ratio,byy.ratio⟩,⟨az.ratio,bz.ratio⟩,
    simple_excludes left ax,simple_excludes right byy,simple_excludes left cz,?_,?_,?_,?_⟩
  · rw [mul_comm]
    exact simple_excludes left (ax.mul ay)
  · rw [mul_comm]
    exact simple_excludes left (ax.mul az)
  · rw [mul_comm]
    exact simple_excludes right (byy.mul bz)
  rw [mul_comm _ (x ⋆₃ x)]
  exact simple_excludes left (ax.mul (az.mul ay))

end
end Three.Shear
