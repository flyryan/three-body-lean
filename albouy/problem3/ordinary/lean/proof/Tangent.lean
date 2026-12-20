import Exceptional
import Radical

/-! From a principal prime to its velocity tangent hyperplane. -/
namespace Three
noncomputable section
open MvPolynomial

/-- Ring derivative along a given homomorphism. -/
structure Rule {A E : Type*} [CommRing A] [CommRing E] (φ : A →+* E) (D : A → E) :
    Prop where
  add (f g) : D (f+g)=D f+D g
  mul (f g) : D (f*g)=D f*φ g+φ f*D g

namespace Rule
variable {A E : Type*} [CommRing A] [CommRing E] {φ : A →+* E} {D : A → E}

lemma zero (d : Rule φ D) : D 0=0 :=
  add_left_cancel (show D 0+D 0=D 0+0 by rw [←d.add,zero_add,add_zero])
lemma one (d : Rule φ D) : D 1=0 :=
  add_left_cancel (show D 1+D 1=D 1+0 by simpa using (d.mul 1 1).symm)
lemma neg (d : Rule φ D) (f) : D (-f)= -D f :=
  eq_neg_of_add_eq_zero_left (by rw [←d.add,neg_add_cancel,d.zero])
lemma sub (d : Rule φ D) (f g) : D (f-g)=D f-D g := by
  rw [sub_eq_add_neg,d.add,d.neg,sub_eq_add_neg]

lemma post {F : Type*} [CommRing F] (d : Rule φ D) (ψ : E →+* F) :
    Rule (ψ.comp φ) (ψ ∘ D) := by
  constructor
  · intro f g; simp [d.add]
  · intro f g; simp [d.mul]
end Rule

variable {A E : Type*} [CommRing A] [Field E] {φ : A →+* E} {D : A → E}

/-- The derivative descends to polynomial expressions in the image if
it kills relations. -/
def descend (d : Rule φ D) (annih : ∀ a, φ a=0 → D a=0) : Jet E where
  atPair x y := ∃ a, φ a=x ∧ D a=y
  one := ⟨1,map_one _,d.one⟩
  add := by
    rintro _ _ _ _ ⟨a,rfl,rfl⟩ ⟨b,rfl,rfl⟩
    exact ⟨a+b,map_add _ _ _,d.add _ _⟩
  neg := by
    rintro _ _ ⟨a,rfl,rfl⟩
    exact ⟨-a,map_neg _ _,d.neg _⟩
  mul := by
    rintro _ _ _ _ ⟨a,rfl,rfl⟩ ⟨b,rfl,rfl⟩
    exact ⟨a*b,map_mul _ _ _,d.mul _ _⟩
  atZero := by
    rintro _ ⟨a,h,rfl⟩
    exact annih a h

lemma kill {f : A} (ker : ∀ a, φ a=0 ↔ f ∣ a) (d : Rule φ D)
    (df : D f=0) : ∀ a, φ a=0 → D a=0 := by
  intro a ha
  obtain ⟨r,rfl⟩ := (ker a).mp ha
  rw [d.mul,df,(ker f).mpr (dvd_refl _),zero_mul,zero_mul,add_zero]

variable {K : Type*} [Field K]

def gradL (φ : Poly K →+* E) (p : Poly K) : V E :=
  fun i => φ (pderiv (Sum.inl i) p)
def gradR (φ : Poly K →+* E) (p : Poly K) : V E :=
  fun i => φ (pderiv (Sum.inr i) p)
def partialV (φ : Poly K →+* E) (a b : V E) (p : Poly K) :=
  gradL φ p ⋆₃ a + gradR φ p ⋆₃ b

lemma partialV_rule (φ : Poly K →+* E) (a b : V E) : Rule φ (partialV φ a b) := by
  constructor
  · intro f g
    simp only [partialV,gradL,gradR,dot3,map_add];ring
  · intro f g
    simp only [partialV,gradL,gradR,dot3,pderiv_mul,map_add,map_mul];ring

lemma partialV_C (φ : Poly K →+* E) (a b : V E) (c : K) : partialV φ a b (C c)=0 := by
  simp [partialV,gradL,gradR,dot3]

lemma partialV_left (φ : Poly K →+* E) (a b : V E) (i : Fin 3) :
    partialV φ a b (left K i)=a i := by
  fin_cases i <;> simp [partialV,gradL,gradR,dot3,left,pderiv_X]

lemma partialV_right (φ : Poly K →+* E) (a b : V E) (i : Fin 3) :
    partialV φ a b (right K i)=b i := by
  fin_cases i <;> simp [partialV,gradL,gradR,dot3,right,pderiv_X]

theorem velocity_plane {f : Poly K} {ψ : Poly K →+* E}
    (ker : ∀ p, ψ p=0 ↔ f ∣ p) (x y : V K) :
    Plane ((ψ.comp C) ∘ x) ((ψ.comp C) ∘ y) (ψ ∘ left K) (ψ ∘ right K)
      (gradL ψ f) (gradR ψ f) := by
  intro du dw eq
  have d := partialV_rule ψ du dw
  let J := descend d (kill ker d eq)
  exact ⟨J,fun i => ⟨C (x i),rfl,partialV_C ..⟩,fun i => ⟨C (y i),rfl,partialV_C ..⟩,
    fun i => ⟨left K i,rfl,partialV_left ..⟩,fun i => ⟨right K i,rfl,partialV_right ..⟩⟩

/-- Free streaming in two consecutive pair coordinates over a position
field. No assumption on derivatives of the roots is required here. -/
structure Free (D : Poly K → Poly K) (x y : V K) : Prop where
  rule : Rule (RingHom.id _) D
  posX (i) : D (C (x i))=left K i
  posY (i) : D (C (y i))=right K i
  vel (i) : D (X i)=0

def quotientJet {f : Poly K} {ψ : Poly K →+* E}
    (ker : ∀ p, ψ p=0 ↔ f ∣ p) {D : Poly K → Poly K} {x y : V K}
    (d : Free D x y) (stable : f ∣ D f) : Jet E :=
  descend (φ:=ψ) (D:=ψ ∘ D) (d.rule.post ψ) (kill ker (d.rule.post ψ) ((ker _).mpr stable))

theorem free_frame {f : Poly K} {ψ : Poly K →+* E}
    (ker : ∀ p, ψ p=0 ↔ f ∣ p) {D : Poly K → Poly K} {x y : V K}
    (d : Free D x y) (stable : f ∣ D f) (xy : x ×₃ y ≠ 0) :
    Frame (quotientJet ker d stable) ((ψ.comp C) ∘ x) ((ψ.comp C) ∘ y)
      (ψ ∘ left K) (ψ ∘ right K) := by
  refine ⟨?_,fun i => ⟨C (x i),rfl,congrArg ψ (d.posX i)⟩,
    fun i => ⟨C (y i),rfl,congrArg ψ (d.posY i)⟩,
    fun i => ⟨left K i,rfl,by simp [left,d.vel]⟩,
    fun i => ⟨right K i,rfl,by simp [right,d.vel]⟩,
    _,_,velocity_plane ker x y⟩
  rw [←map_cross]
  obtain ⟨i,hi⟩ := exists_coord xy
  intro e
  exact hi ((ψ.comp C).injective ((congrFun e i).trans (map_zero (ψ.comp C)).symm))

#print axioms velocity_plane
#print axioms free_frame
end
end Three
