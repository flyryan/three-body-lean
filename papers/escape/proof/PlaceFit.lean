import PlaceTravel

/-! Real velocity directions may be read from the base and a permitted altitude vector. -/
namespace Three.Place
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval
variable {E : Type} [Field E] {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot}
  {φ : Phase →+* E} {r : Snapshot} {t : Edge} {k : Link (φ.comp sc) (RingHom.id ℝ)}
  {W T : V ℝ}


def pair {L : Type} (B H : V L) (j : Bool) := if j then H else B

lemma baseSpeed (s : m.Valid r) (b : B t r.1.pair ×₃ B t r.2.pair=0) :
    ∃ x : ℝ, B t r.2.pair=x • bearing t r.1.pair := by
  obtain ⟨x,i⟩ := tilt_real (base_ne s t) b
  exact ⟨x*dist r.1.pair t,by rw [bearing,mul_smul,unnorm _ (Place.positive s t).ne',i]⟩

lemma Arrival.access [CharZero E] {P : V E} (a : Arrival φ t r k P T)
    (s : m.Valid r) (b : B t r.1.pair ×₃ B t r.2.pair=0)
    (v : ∃ x : ℝ, Axial.H t r.2.pair=x • T) :
    Access φ t r k (pair (unit φ t) P) (pair (bearing t r.1.pair) T) := by
  refine ⟨a.q,a.l,?_,?_,?_,a.nz,nonzero (base_ne s t) (Place.positive s t).ne',?_⟩
  · rintro (_|_)
    · exact a.e
    exact a.link
  · rintro (_|_) <;> rw [direction,hom]
    · exact ⟨(φ (rootVar t))⁻¹,rfl⟩
    exact a.side
  · intro Z z f
    obtain ⟨l,i⟩ := (Fibre.fixes_iff z).mp f
    have d : Z ∘ (φ ∘ position)=0 := funext i
    have e : Z ∘ B t (φ ∘ position)=0 := by rw [diffB z,d];exact zero_axis t false
    have j : Z ∘ Axial.H t (φ ∘ position)=0 := by rw [diffH z,d];exact zero_axis t true
    rintro (_|_)
    · exact (Place.held z e).2
    refine a.fixed Z ⟨z,l⟩ (f _) ?_ j
    rw [spanArm,prodD z,dif_two z,zero_mul,show Z (φ (rootVar (Axial.left t)))=0 from f _,
      mul_zero,zero_add]
  rintro (_|_)
  · exact baseSpeed s b
  exact v

end
end Three.Place
