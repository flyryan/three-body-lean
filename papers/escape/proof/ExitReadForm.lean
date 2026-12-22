import ExitGermFinal

/-! Polynomial evaluation commutes with the field map. -/
namespace Three.ExitRead
noncomputable section
open Filter Topology Set ExitLift ExitGerm ExitRank ExitPartial ExitInitial ExitLowest 
variable {Z U V : ℝ → Edge → ℝ} {a b c : Edge → ℝ} {s t : ℝ} {f : MvPolynomial Edge ℝ}


def image (Z : ℝ → Edge → ℝ) (i : Edge) := put (fun s=>Z s i)

lemma transfer (Z : ℝ → Edge → ℝ) (R : Form) :
    value k time (image Z) R =
      put (fun s=>value (RingHom.id ℝ) s (Z s) R) := by
  induction R using MvPolynomial.induction_on with
  | C x => simp only [ExitPartial.const];rfl
  | add p q h i => simp only [map_add,h,i];rfl
  | mul_X p i h =>
    cases i with
    | none => simp only [map_mul,at_time,h];rfl
    | some i => simp only [map_mul,coord,h];rfl

lemma on_plane (Z : ℝ → Edge → ℝ) (a b c : Edge→ℝ) (x y : ℝ) :
    ExitShift.shift k (image Z) (tangent k time a b) (curve k time a b c) x y =
      image (fun s=>ExitShift.shift (RingHom.id ℝ) (Z s) (velocity a b s) (orbit a b c s) x y) := by
  funext i
  simp only [ExitShift.shift,image,velocity,orbit,tangent,curve,sq,show (2:E)=1+1 from one_add_one_eq_two.symm,
    show (2:ℝ)=1+1 from one_add_one_eq_two.symm]
  rfl

lemma sum (U V : ℝ → Edge → ℝ) :
    impact time (image U) (image V) = image (fun s=>impact s (U s) (V s)) := by
  funext i
  rfl

end
end Three.ExitRead
