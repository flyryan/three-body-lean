import ChoosePlaneTransfer

/-! Every state on a successful ordinary arc gives the same six-dimensional hull. -/
namespace Three.ChoosePlane
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction SpanSpace ZeroPlane MvPolynomial
variable {m : Data} {h : ℝ} {r t : Snapshot} {n e d : V ℝ} {I : Set ℝ} {Q V₀ : ℝ → Triple} {s : ℝ}


theorem any_plane (m : Data) (h : ℝ) (j : n ≠ 0) : ∃ r, Physical m h n r := by
  obtain ⟨_,p⟩ := ZeroPlane.prescribe m h
  exact ⟨_,move p j⟩

theorem hull (p : Physical m h n r) : Trace.hull m r = Curve.flat m h n :=
  whole_plane p.2.1.1 (sharp p) p.1 p.2.1.2

theorem along (p : Physical m h n r) (a : m.CartesianMotion I Q V₀)
    (j : s ∈ I) (k : (Q s,V₀ s) = r) {t : ℝ} (i : t ∈ I) :
    Physical m h n (Q t,V₀ t) := by
  have u := p.2.2.2.1 a j k
  have l := u.1 (Trace.holds i)
  exact physical l.1 (height_of_motion a i rfl l.1 p.1 u.2.2.1) p.1 l.2

theorem dense (m : Data) (h : ℝ) (j : n ≠ 0) :
    equationsOf {r | Physical m h n r} = equationsOf (Curve.flat m h n) := by
  obtain ⟨_,p⟩ := any_plane m h j
  obtain ⟨I,Q,V₀,z,x,u⟩ := p.2.2.1
  refine le_antisymm ?_ (Family.antitone (S:={r | Physical m h n r}) (fun _ v => v.2.1))
  rw [←(p.2.2.2.1 u z x).2.1]
  apply Family.antitone
  rintro _ ⟨s,i,rfl⟩
  exact along p u z x i

theorem properties (m : Data) (h : ℝ) (j : n ≠ 0) :
    m.Persists (Curve.flat m h n) ∧ m.algebraicOnEnergy h (Curve.flat m h n) ∧
    (cartEquations (Curve.flat m h n)).IsPrime ∧ (cartEquations (Curve.flat m h n)).height = 6 ∧
    (equationsOf (Curve.flat m h n)).IsPrime ∧ (equationsOf (Curve.flat m h n)).height = 6 := by
  obtain ⟨r,p⟩ := any_plane m h j
  have k := p.2.1.1
  rw [←hull p]
  have t := sharp p
  exact ⟨Trace.persistent m r,Trace.closed k,Trace.cart_prime k,t,
    (same_prime (Trace.level k)).mp (Trace.cart_prime k),
    (cartesian_count (m:=m) (S:=Trace.hull m r) (fun _ v => v.1)).symm.trans t⟩

end
end Three.ChoosePlane
