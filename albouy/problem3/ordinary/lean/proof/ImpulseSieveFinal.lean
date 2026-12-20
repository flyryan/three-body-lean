import ImpulseSieveWitness

/-! Two dense slices for the zero-coupling rank test. -/
namespace Three.ImpulseSieve
noncomputable section
open RealPhase hiding State
open Filter Topology ImpulseGeometry ImpulseBridge
variable {q v : Point}

open MvPolynomial

/-- The complement is contained in a proper real algebraic hypersurface. -/
def Abundant (R : Point → Prop) :=
  ∃ p : Poly ℝ, p≠0 ∧ IsOpen {v | eval v p ≠ 0} ∧ Dense {v | eval v p ≠ 0} ∧
    ∀ v : Point, eval v p ≠ 0 → R v

/-- Fix all positions, even a collinear triple. -/
theorem at_positions (h : Apart q) :
    Abundant fun v => ∀ m : Data, Eligible m (q,v) :=
  available ((freely_moving q h).mono fun _ b => b.eligible)

/-- Fix any noncollinear velocity triple having distinct relative speeds. -/
theorem at_velocities (h : pole v ≠ 0)
    (d : ∀ e f, e ≠ f → speed v e ≠ speed v f) :
    Abundant fun q => ∀ m : Data, Eligible m (q,v) :=
  available ((freely_placed v h d).mono fun _ b => b.eligible)

theorem velocity_slice (m : Data) (h : Apart q) :
    IsOpen {v | Eligible m (q,v)} ∧ Dense {v | Eligible m (q,v)} := by
  obtain ⟨_,_,_,d,g⟩ := at_positions h
  exact ⟨(open_eligible m).preimage (continuous_const.prodMk continuous_id'),
    d.mono fun v i => g v i m⟩

theorem position_slice (m : Data) (h : pole v ≠ 0)
    (s : ∀ e f, e ≠ f → speed v e ≠ speed v f) :
    IsOpen {q | Eligible m (q,v)} ∧ Dense {q | Eligible m (q,v)} := by
  obtain ⟨_,_,_,d,g⟩ := at_velocities h s
  exact ⟨(open_eligible m).preimage (continuous_id'.prodMk continuous_const),
    d.mono fun q i => g q i m⟩

theorem full_slice (h : Apart q) :
    Abundant fun v => ∀ m : Data,
     (∀ s t : ℝ, Apart (q + s • PathForce.A m v + t • v)) ∧
     (∀ s : Fin 12 → ℝ, Function.Injective s →
       DifferentiableAt ℝ (ImpulseBridge.row m s) (q,v) ∧
       Function.Injective (fun i => fderiv ℝ (ImpulseBridge.row m s) (q,v) (slice v i))) := by
  obtain ⟨p,hp,b,d,g⟩ := at_positions h
  refine ⟨p,hp,b,d,fun v i m => ?_⟩
  exact ⟨(g v i m).freedom,fun s j => ⟨(g v i m).diff s,(g v i m).rank j⟩⟩

end
end Three.ImpulseSieve
