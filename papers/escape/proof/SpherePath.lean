import SphereParameter

/-! Connect a direction perpendicular to the current velocity to any second direction in the angular kernel. -/
namespace Three.Sphere
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place
variable {E L : Type} [Field E] [Field L] {g : ℝ →+* E} {f : ℝ →+* L}
  {Q U V₁ W A : Idx → E} {q u v w : Idx → L} {a b : E} {m : Data}
  {ι : E →+* L} {t : L} {k : Link (ι.comp g) g} {φ : Phase →+* E}


def axisPath (ι : E →+* L) (t : L) (A W : Idx → E) :=
  (ι ∘ A)+t • ((ι ∘ W)-(ι ∘ A))

lemma start (i : ∀ e, k.rel (ι e) e) (z : k.rel t 0) (A W : Idx → E) :
    k.vec (axisPath ι t A W) A := by
  have a : k.vec (ι ∘ A) A := fun j => i _
  have b : k.vec (ι ∘ W) W := fun j => i _
  have e := k.sum a (k.scale z (k.difference b a))
  rwa [zero_smul,add_zero] at e

lemma finish (i : ∀ e, k.rel (ι e) e) (z : k.rel t 1) (A W : Idx → E) :
    k.vec (axisPath ι t A W) W := by
  have a : k.vec (ι ∘ A) A := fun j => i _
  have b : k.vec (ι ∘ W) W := fun j => i _
  have e := k.sum a (k.scale z (k.difference b a))
  rwa [one_smul,add_sub_cancel] at e

lemma pathZero (h : spin m g Q A=0) (j : spin m g Q W=0) (ι : E →+* L) (t : L) :
    spin m (ι.comp g) (ι ∘ Q) (axisPath ι t A W)=0 := by
  rw [axisPath,spin_change,spinSub,←spinMap,←spinMap,h,j]
  rw [show ι ∘ (0:V E)=0 from funext fun _ => map_zero ι,sub_zero,smul_zero,add_zero]

lemma turned (b : spin m (φ.comp sc) (φ ∘ position) W=0)
    (e : weight m (φ.comp sc) W W≠0) :
    Same m φ (mirror m (φ.comp sc) (φ ∘ velocity) W) := by
  refine ⟨Sphere.norm e,?_⟩
  rw [mirror,spin_change,b,smul_zero,add_zero]

end
end Three.Sphere
