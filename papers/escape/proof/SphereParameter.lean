import SphereTangent

/-! An indeterminate can be specialized to either endpoint of a line, with a partial evaluation of rational expressions. -/
namespace Three.Sphere
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction Axial Umbilic Stretch Oval Place
variable {E L : Type} [Field E] [Field L] {g : ℝ →+* E} {f : ℝ →+* L}
  {Q U V₁ W A : Idx → E} {q u v w : Idx → L} {a b : E} {m : Data}


def Endpoint (g : ℝ →+* E) (ι : E →+* L) (X : L) (v : E) :=
  ∃ k : Link (ι.comp g) g, (∀ e, k.rel (ι e) e) ∧ k.rel X v

open Polynomial

lemma parameter (g : ℝ →+* E) {p : Prop}
    (b : ∀ (L : Type) [Field L] (ι : E →+* L) (x : L),
      (∀ t : E, Endpoint g ι x t) → p) : p := by
  let L := FractionRing (Polynomial E)
  let f := algebraMap (Polynomial E) L
  have i : Function.Injective f := IsFractionRing.injective _ _
  apply b L (f.comp C) (f X)
  intro t
  let s := evalRingHom t
  have e : RingHom.ker f≤RingHom.ker s := by
    intro x h
    rw [RingHom.mem_ker,←map_zero f] at h
    rw [RingHom.mem_ker,i h,map_zero]
  have y (v : E) : Share f s (f (C v)) v := by
    simpa only [s,coe_evalRingHom,eval_C] using Share.common f s (C v)
  refine ⟨Link.ofShare e (fun r => y (g r)),y,?_⟩
  change Share f s (f X) t
  simpa only [s,coe_evalRingHom,eval_X] using Share.common f s X

end
end Three.Sphere
