import IncidenceData

/-! The normal ideal and a criterion for every position in an allowed plane. -/
namespace Three.Incidence
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction SpanSpace MvPolynomial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}
  {t : Edge} {q v : Triple} {x y : Point} {j : Edge}
  {r₀ r₁ : Snapshot} {w : Triple} {p : Point}
  {n e x₀ y₀ z₀ : V ℝ} {i : Fin 4}
  {I : Ideal R} {x₁ y₁ : V ℝ} {p : R} {a b : ℝ} {F : Normals}


def ideal (S : Set Snapshot) := (positionEquations S).comap atArea

def cone (S : Set Snapshot) (n : V ℝ) := ideal S ≤ RingHom.ker (eval n)

lemma Case.primeNormals (w : Case m h S) : (ideal S).IsPrime := by
  let _ := Tilt.pos_prime w.shell w.prime
  exact Ideal.comap_isPrime atArea _

lemma Case.pull (w : Case m h S) (a b : V ℝ) (f : R) (e : f∈positionEquations S) :
    inNormal a b f ∈ ideal S := by
  change atArea (inNormal a b f)∈positionEquations S
  intro r i
  rw [Triple.pair,eval_area,eval_normal]
  conv_lhs =>
    arg 1
    rw [←one_smul ℝ ((r.1.b-r.1.a) ×₃ (r.1.c-r.1.b)),shear,shear]
  exact w.all.closed (x:=r.1.b-r.1.a) (y:=r.1.c-r.1.b) (fun _ g => g r i) _ _ _ _ _ e

lemma Case.in_plane (w : Case m h S) (g : n≠0) (u : cone S n)
    (k : Frame.inPlane n r) (f : R) (e : f∈positionEquations S) :
    eval r.1.pair f=0 := by
  obtain ⟨a,x⟩ := recover g ((dot_comm _ _).trans k.1)
  obtain ⟨b,y⟩ := recover g ((dot_comm _ _).trans k.2.1)
  have j : eval n (inNormal a b f)=0 := u (w.pull a b f e)
  rw [eval_normal,x,y] at j
  exact j

theorem Case.contains (w : Case m h S) (g : n≠0) (u : cone S n)
    (b : r∈m.shell h 0) (k : Frame.inPlane n r) : r∈S := by
  apply (Shear.compare w.shell w.prime w.closed w.flow w.k
    (Trace.level b) (Trace.persistent m r)).mpr _ (Trace.seed b.1)
  intro f e y d
  exact w.in_plane g u (Trace.keep_plane b.1 k y d) f e

end
end Three.Incidence
