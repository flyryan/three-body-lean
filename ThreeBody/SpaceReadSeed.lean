module

public import ThreeBody.SpaceReadPhysical

/-! # Computable changes of series center and exact clock readings -/
@[expose] public section
open Set Filter Real
open scoped Topology RealInnerProductSpace
namespace ThreeBody.Space

open ThreeBody.Release
namespace Reading
open Arithmetic Horizon.Shared
open Enclosures hiding Point
variable {M : Masses} {e s u t : ℝ} {z : ℝ → Phase} {A B I : Sphere}
  {q l r : ℚ} {m n j k : ℕ} {c : Circuit.Plan} {d : Input}
  {v : ℝ → Sphere} {w : Array Point}

/-- The infinite trajectory is used solely in the erased specification. -/
def Usable (d : Input) : Prop :=
  ∃ (M : Masses) (e : ℝ) (I : Sphere) (v : ℝ → Sphere),
    Describes d M e (width M e) I ∧ DiskData v (coeffs M e I)

lemma usable (hd : Describes d M e (width M e) I) (hv : DiskData v (coeffs M e I)) :
    Usable d := ⟨_,_,_,_,hd,hv⟩

lemma Usable.ready (h : Usable d) (c : Circuit.Plan) : Horizon.Shared.Ready c d := by
  obtain ⟨_,_,_,_,hd,_⟩ := h
  exact Horizon.Shared.ready c hd

lemma Usable.consistent (h : Usable d) (c : Circuit.Plan) (hq : |q| < 1) :
    Consistent (readPoint c d (h.ready c) q hq) := by
  obtain ⟨_,_,_,_,hd,hv⟩ := h
  exact ⟨_,computes hd hv _ hq⟩

@[noinline] def atArgument (c : Circuit.Plan) (d : Input) (h : Usable d) (q : ℚ)
    (hq : |q| < 1) : Row Number :=
  nameRow (readPoint c d (h.ready c) q hq) (h.consistent c hq)

theorem atArgument_ok (hd : Describes d M e (width M e) I)
    (hv : DiskData v (coeffs M e I)) (c : Circuit.Plan) (h : Usable d) (hq : |q| < 1) :
    RelRow Value (atArgument c d h q hq) (v q) :=
  nameRow_ok _ (computes hd hv (h.ready c) hq)

theorem usable_height (c : Circuit.Plan) (h : Usable d) (hq : |q| < 1) :
    0 < (atArgument c d h q hq).2.2.val := by
  obtain ⟨_,_,_,_,hd,hv⟩ := h
  exact height_pos (atArgument_ok hd hv c _ hq) (hv.positive _ (interior hq))

def shifted (c : Circuit.Plan) (d : Input) (h : Usable d) (q : ℚ) (hq : |q| < 1) : Input :=
  replaceSeed d (atArgument c d h q hq)

def physicalTime (c : Circuit.Plan) (d : Input) (h : Usable d) (q : ℚ) (hq : |q| < 1) :=
  clockValue (atArgument c d h q hq) (usable_height c h hq)

theorem shifted_ok (hd : Describes d M e (width M e) I) (hv : DiskData v (coeffs M e I))
    (c : Circuit.Plan) (h : Usable d) (hq : |q| < 1) :
    Describes (shifted c d h q hq) M e (width M e) (v q) :=
  replaceSeed_ok hd (atArgument_ok hd hv c h hq)

theorem physicalTime_ok (hd : Describes d M e (width M e) I)
    (hv : DiskData v (coeffs M e I)) (c : Circuit.Plan) (h : Usable d) (hq : |q| < 1) :
    (physicalTime c d h q hq).val = stamp (v q) :=
  clockValue_ok (atArgument_ok hd hv c h hq) _

theorem shifted_again (H : Run M e z)
    (hd : Describes d M e (width M e) (globe M e z s))
    (c : Circuit.Plan) (h : Usable d) (hq : |q| < 1) :
    Usable (shifted c d h q hq) :=
  usable (shifted_ok hd (H.window s) c h hq) (H.window (s + expanded (width M e) q))

theorem time_error (hd : Describes d M e (width M e) I)
    (hv : DiskData v (coeffs M e I)) (c : Circuit.Plan) (h : Usable d) (hq : |q| < 1) :
    let p := physicalTime c d h q hq
    Approximates (approx p.data p.readable) (stamp (v q)) := by
  have ha := number_approximations (physicalTime c d h q hq)
  rw [physicalTime_ok hd hv] at ha
  exact ha

end Reading

end ThreeBody.Space
