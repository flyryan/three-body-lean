import AxialChoice

/-! A base vector and twice the altitude to its midpoint. These are linear
combinations with integer coefficients, without a chosen spatial frame. -/
namespace Three.Axial
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction
variable {A E : Type} [CommRing A] [CommRing E] {φ : A →+* E} {D : A → E}

def B (t : Edge) (q : Idx → A) := sides q t
def H (t : Edge) (q : Idx → A) : V A :=
  let x := sides q .x
  let y := sides q .y
  match t with
  | .x => x+y+y
  | .y => x+x+y
  | .z => x-y
def axis (t : Edge) (b : Bool) (q : Idx → A) : V A := if b then H t q else B t q

lemma commutes (f : A → E) (a : ∀ u v, f (u+v)=f u+f v)
    (k : ∀ u v, f (u-v)=f u-f v) (t : Edge) (b) (q : Idx → A) :
    f ∘ axis t b q=axis t b (f ∘ q) := by
  funext i
  cases b <;> cases t <;> simp [axis,B,H,sides,a,k]

lemma hom (φ : A →+* E) (t : Edge) (b) (q : Idx → A) :
    φ ∘ axis t b q=axis t b (φ ∘ q) :=
  commutes φ (map_add φ) (map_sub φ) t b q

lemma diff (d : Rule φ D) (t : Edge) (b) (q : Idx → A) :
    D ∘ axis t b q=axis t b (D ∘ q) :=
  commutes D d.add d.sub t b q

lemma zero_axis (t : Edge) (b) : axis t b (0 : Idx → A)=0 := by
  funext i
  cases b <;> cases t <;> simp [axis,B,H,sides]

lemma scale (l : A) (t : Edge) (b) (q : Idx → A) :
    axis t b (l • q)=l • axis t b q := by
  funext i
  cases b <;> cases t <;> simp [axis,B,H,sides,mul_add,mul_sub]

lemma add (t : Edge) (b) (q r : Idx → A) :
    axis t b (q+r)=axis t b q+axis t b r := by
  funext i
  cases b <;> cases t <;> simp [axis,B,H,sides] <;> abel

lemma sub (t : Edge) (b) (q r : Idx → A) :
    axis t b (q-r)=axis t b q-axis t b r := by
  rw [sub_eq_add_neg,←neg_one_smul A r,add,scale,neg_one_smul,sub_eq_add_neg]

lemma determines {F : Type} [Field F] [CharZero F] (t : Edge) {q : Idx → F}
    (l : ∀ b, axis t b q=0) : q=0 := by
  have a : B t q=0 := l false
  have e : H t q=0 := l true
  funext i
  rcases i with i|i <;> have v := congrFun a i <;> have w := congrFun e i <;>
    cases t <;> simp only [B,H,sides,Pi.add_apply,Pi.sub_apply,Function.comp_apply,
      Pi.zero_apply] at v w ⊢
  · exact v
  · linear_combination (w-v)/2
  · linear_combination (w+v)/2
  · linear_combination (w-v)/2
  · exact v
  linear_combination (v-w)/2

end
end Three.Axial
