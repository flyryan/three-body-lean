import RateOvalFinal

/-! Bring a relation in one reading back to the twelve Cartesian coordinates. -/
namespace Three.RateWidth
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction MvPolynomial Set Filter Topology RateModel BoundaryFocus
variable {q v : Triple} {m : Data} {h : ℝ} {S : Set Snapshot} {ℓ : V ℝ}


def polynomial (i : Idx) (p : Polynomial R) : CartesianRing :=
  Tilt.split.symm (Polynomial.eval₂ C (X i) p)

lemma formula (i : Idx) (p : Polynomial R) (r : Snapshot) :
    eval (cartVars r) (polynomial i p)=
      Polynomial.eval₂ (eval r.1.pair) (r.2.pair i) p := by
  rw [←Freedom.read,RingHom.comp_apply]
  change eval₂Hom _ _ (Tilt.split (Tilt.split.symm _))=_
  rw [AlgEquiv.apply_symm_apply,Freedom.at_snapshot]

def wide (S : Set Snapshot) (i : Idx) (r : Snapshot) :=
  readings S r.1 i ∈ 𝓝 (r.2.pair i)

lemma mono {T : Set Snapshot} (a : S ⊆ T) {r : Snapshot} {i : Idx}
    (b : wide S i r) : wide T i r :=
  Filter.mem_of_superset b (Set.image_mono fun _ h=>a h)

lemma infinite {r : Snapshot} {i : Idx} (a : wide S i r) :
    (fibre S r.1).Infinite :=
  fun h=>infinite_of_mem_nhds (r.2.pair i) a (h.image (fun v : Triple=>v.pair i))

lemma proper (w : S.Nonempty) : positionEquations S ≠ ⊤ := by
  obtain ⟨r,k⟩:=w
  intro e
  have h : (1:R)∈positionEquations S := by rw [e]; trivial
  exact one_ne_zero ((map_one _).symm.trans (h r k))

end
end Three.RateWidth
