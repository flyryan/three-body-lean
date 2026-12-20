import ImpulseBridgeRates

/-! Injectivity for an arbitrary twelve distinct shifts by restriction to the eight-parameter slice. -/
namespace Three.ImpulseBridge
noncomputable section
open RealPhase hiding State
open Filter Topology ImpulseGeometry
variable {p : State} {A : Point → Point} {e : Edge} {c : Edge → ℝ}
variable {i : Input} {s : Fin 12 → ℝ}

lemma Good.single (b : Good c A p) (t : ℝ) : DifferentiableAt ℝ (reading c A t) p :=
  ((b.regular t .x).add (b.regular t .y)).add (b.regular t .z)

theorem Good.total (b : Good c A p) (s : Fin 12 → ℝ) :
    DifferentiableAt ℝ (readings c A s) p :=
  differentiableAt_pi.mpr fun j => b.single (s j)

lemma Good.vanish (b : Good c A p)
    (v : fderiv ℝ (readings c A s) p (slice p.2 i) = 0) (j : Fin 12) :
    Impulse.change (b.base .x) (b.delta .x i) (s j) +
    Impulse.change (b.base .y) (b.delta .y i) (s j) +
    Impulse.change (b.base .z) (b.delta .z i) (s j) = 0 := by
  have u := fderiv_pi (φ:=fun i => reading c A (s i)) (fun k => b.single (s k))
  unfold readings at v
  rw [u] at v
  have eq : fderiv ℝ (reading c A (s j)) p (slice p.2 i) = 0 := congrFun v j
  have t := direction (b.single (s j)) eq
  exact (((b.rate i (s j) .x).add (b.rate i (s j) .y)).add (b.rate i (s j) .z)).unique t

lemma Good.zero (b : Good c A p) (ht : Function.Injective s)
    (v : fderiv ℝ (readings c A s) p (slice p.2 i) = 0) : i=0 := by
  obtain ⟨x,y,z⟩ := Impulse.twelve
    (b.split (show Edge.x ≠ .y by decide))
    (b.split (show Edge.x ≠ .z by decide))
    (b.split (show Edge.y ≠ .z by decide)) ht (b.vanish v)
  have l (e) : Impulse.zero (b.delta e i) := by
    cases e
    · exact x
    · exact y
    · exact z
  exact injection b.velocity b.hi (fun e => (b.wi e).ne') b.smooth
    (fun e => (l e).2.2) (fun e => (l e).1) (fun e => (l e).2.1)

/-- A twelve by eight Jacobian of full column rank, for any distinct real shifts. -/
theorem Good.rank (b : Good c A p) (ht : Function.Injective s) :
    Function.Injective (fun i => fderiv ℝ (readings c A s) p (slice p.2 i)) := by
  intro i j eq
  apply sub_eq_zero.mp
  apply b.zero ht
  rw [map_sub,map_sub,sub_eq_zero]
  exact eq

end
end Three.ImpulseBridge
