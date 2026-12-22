import PhaseResolveFinal

/-! The signed position parameters give physical separations on the positive sheet. -/
namespace Three.PhaseLaunch
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential PhaseLift PhaseRoots PhasePath PhaseResolve 
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {X Y : V ℝ} {A D R k α β : ℝ}

lemma aligned (m : Data) (t : Edge) (d : Basis j ℓ e X Y) (A D : ℝ) :
    Aligned t j ℓ (site m t j X Y A D).pair := by
  constructor
  · rw [PhaseResolve.fixed,scaled_cross,d.1.2,smul_zero]
  rw [rotating,dot_mul,d.2.2.1,mul_zero]

lemma squares (m : Data) (t : Edge) (d : Basis j ℓ e X Y) (A D : ℝ) :
    let q:=(site m t j X Y A D).pair
    B t q ⋆₃ B t q=A^2 ∧ Axial.H t q ⋆₃ Axial.H t q=D^2 := by
  have a:=congrArg (fun u:V ℝ=>u ⋆₃ u) (PhaseResolve.fixed m t j X Y A D)
  have b:=congrArg (fun u:V ℝ=>u ⋆₃ u) (rotating m t j X Y A D)
  rw [unit_sq d.1.1] at a
  rw [unit_sq d.2.1] at b
  cases j
  · exact ⟨a,b⟩
  exact ⟨b,a⟩

lemma layout (m : Data) (t : Edge) (l : ℓ≠0) (d : Basis j ℓ e X Y) (p : 0<A) (D : ℝ) :
    Layout m t j ℓ e (site m t j X Y A D) ∧
    RealPhase.dist (site m t j X Y A D).pair t=A := by
  have c:=(squares m t d A D).1
  have q:RealPhase.dist (site m t j X Y A D).pair t=A:=
    (sq_eq_sq₀ (d_nn _ _) p.le).mp ((base_sq t _).trans c)
  have f:=aligned m t d A D
  have n:B t (site m t j X Y A D).pair≠0:=by
    intro k
    rw [k,zero_dot] at c
    exact (pow_pos p 2).ne c
  refine ⟨⟨(Triple.admissible _).mp (PhasePotential.apart n (perp l f)),
    m.body_centered _,f,?_⟩,q⟩
  rintro rfl
  have z : B t (site m t false X Y A D).pair=A • X:=PhaseResolve.fixed m t false X Y A D
  rw [Place.bearing,Place.normed,q,z,inv_smul_smul₀ p.ne',d.2.2.2 rfl]

end
end Three.PhaseLaunch
