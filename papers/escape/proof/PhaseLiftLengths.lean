import PhaseLiftSigns

/-! A signed energy identity always implies the corresponding polynomial law. -/
namespace Three.PhaseLift
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential MvPolynomial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {F G : Snapshot → ℝ} {D W : Snapshot → V ℝ}

def Lengths (m : Data) (h : ℝ) (t : Edge) (j : Bool) (e : V ℝ) (r : Snapshot)
    (u v : ℝ) :=
  u≠0 ∧ v≠0 ∧ baseSquare t r=u^2 ∧ sumSquare t r=v^2 ∧
    (j=false → orientedLength t e r=u) ∧ speed m t j r-h=core m t/u+flank m t/v

lemma clear {c d k u v : ℝ} (a : k*u*v=c*v+d*u) :
    signed c d k u (v^2)=0 ∧ paired c d k (u^2) (v^2)=0 := by
  constructor
  · have b:(k*u-c)*v=d*u:=by rw [sub_mul,a,add_sub_cancel_left]
    rw [signed,←mul_pow,b,mul_pow,sub_self]
  have b:k^2*u^2*v^2-c^2*v^2-d^2*u^2=2*c*d*u*v:=by
    rw [←mul_pow,←mul_pow,a]
    ring
  rw [paired,b]
  ring

lemma Lengths.law_zero {u v : ℝ} (d : Lengths m h t j e r u v) : law m h t j e r=0 := by
  have b:=(d.1)
  have c:=d.2.1
  have y:=(clear (k:=speed m t j r-h) (u:=u) (v:=v)
    (c:=core m t) (d:=flank m t) (by rw [d.2.2.2.2.2];field_simp))
  cases j
  · simpa only [law,Bool.false_eq_true,ite_false,d.2.2.2.2.1 rfl,d.2.2.2.1] using y.1
  simpa only [law,ite_true,d.2.2.1,d.2.2.2.1] using y.2

lemma positive_length (n : B t r.1.pair≠0) :
    orientedLength t (Place.bearing t r.1.pair) r=RealPhase.dist r.1.pair t := by
  rw [orientedLength,Place.bearing,Place.normed,mul_dot,←base_sq,pow_two,
    inv_mul_cancel_left₀ (base_pos n).ne']

theorem physical (l : ℓ≠0) (w : twin m t=Jacobi.opposite m (Axial.right t))
    (i : r∈SpinRates.states m h ℓ t j e) :
    Lengths m h t j e r (RealPhase.dist r.1.pair t) (PhasePotential.span t r.1.pair) := by
  have b:=Axial.base_ne i.1.1 t
  have d:=base_pos b
  refine ⟨d.ne',(lt_of_lt_of_le d (lower _ _)).ne',(base_sq t _).symm,
    (span_sq t _).symm,fun a=>by rw [←i.2.2 a,positive_length b],?_⟩
  rw [speed_eq w j i.1.1.2.2,←i.1.2.1,Data.energy,sub_sub_cancel,
    PhasePotential.value w i.1.1.2.1 (perp l i.2.1.1)]

end
end Three.PhaseLift
