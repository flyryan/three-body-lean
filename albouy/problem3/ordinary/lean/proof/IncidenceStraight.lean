import IncidenceCone

/-! Every genuinely longitudinal state on the same level belongs, even on a line in no admissible real plane. -/
namespace Three.Incidence
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction SpanSpace MvPolynomial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}
  {n e x₀ y₀ z₀ : V ℝ} {i : Fin 4}
  {I : Ideal R} {x₁ y₁ : V ℝ} {p : R} {a b : ℝ} {F : Normals}


def probe (r : Snapshot) (j : Fin 4) := Shape.vectors r 0 ×₃ Shape.vectors r j

def axial (r : Snapshot) := ∀ i, probe r i=0

lemma express (v : r∈m.shell h 0) (a : axial r) (b : below r r₀) :
    ∃ c d : ℝ, r₀.1.pair=pack (c • Shape.vectors r 0) (d • Shape.vectors r 0) := by
  obtain ⟨i,j⟩ := SpanSpace.basis v.1 (Trace.state_plane v)
  obtain ⟨g,h,x⟩ := j (r₀.1.b-r₀.1.a) (fun n k => (b n k).1)
  obtain ⟨p,q,y⟩ := j (r₀.1.c-r₀.1.b) (fun n k => (b n k).2.1)
  obtain ⟨z,w⟩ := tilt_real (show Shape.vectors r 0≠0 from sub_ne_zero.mpr v.1.1.1.symm) (a i)
  exact ⟨g+h*z,p+q*z,by rw [Triple.pair,x,y,w,add_smul,add_smul,mul_smul,mul_smul]⟩

theorem Case.longitudinal (w : Case m h S) (v : r∈m.shell h 0) (a : axial r) : r∈S := by
  apply (Shear.compare w.shell w.prime w.closed w.flow w.k
    (Trace.level v) (Trace.persistent m r)).mpr _ (Trace.seed v.1)
  intro f e t j
  obtain ⟨c,d,y⟩ := express (r₀:=t) v a (fun _ k => Trace.keep_plane v.1 k _ j)
  rw [y]
  exact w.at_line _ _ _ f e

end
end Three.Incidence
