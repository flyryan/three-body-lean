import PlaneReadOpen

/-! The countable exceptions all restrict properly to every prescribed plane. -/
namespace Three.PlaneRead
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction _root_.Three.RealPhase.Data.Radial PlaneGap Filter Topology MvPolynomial
variable {m : Data} {h : ℝ} {ℓ n : V ℝ} {S T : Set Snapshot} {r : Snapshot} {ι : Type} {v : ι → Phase} {f : Phase}


lemma test (m : Data) (h : ℝ) (j : n ≠ 0) {P : Ideal Phase}
    (p : P ∈ FreeDirections.list m h) : ∃ b ∈ P, b ∉ equationsOf (slice m h 0 n) := by
  obtain ⟨r,x,u⟩ := ChoosePlane.avoids_one m h j
  by_contra! e
  exact u ⟨Thin.family m P,⟨P,p,rfl⟩,x.1.1,fun _ b => (e _ b) _ ⟨r,x,rfl⟩⟩

def widespread (m : Data) (h : ℝ) (ℓ : V ℝ) (A : Axes n) (P : Snapshot → Prop) :=
  typical fun w => ∀ r, lift m h ℓ A w r → P r

theorem regular (m : Data) (h : ℝ) (j : n ≠ 0) (A : Axes n) :
    widespread m h 0 A (fun r => ¬ ∃ S ∈ FreeDirections.catalogue m h, r ∈ S) := by
  let _ : Countable (FreeDirections.list m h) := (FreeDirections.count m h).to_subtype
  choose b k q using fun i : FreeDirections.list m h => test m h j i.property
  apply typical.mono (avoid ⟨j,cross_zero _⟩ A q)
  rintro _ g r u ⟨_,⟨P,a,rfl⟩,w⟩
  exact g r u ⟨P,a⟩ (RingHom.mem_ker.mp (w.2 (k ⟨P,a⟩)))

theorem typical_plane (m : Data) (h : ℝ) (j : n ≠ 0) (A : Axes n) :
    widespread m h 0 A (ZeroPlane.Physical m h n) := by
  apply typical.mono (regular m h j A)
  intro _ v r k
  exact ZeroPlane.physical k.1.1 (ZeroPlane.six k.1.1 (triangle k) (v r k)) j k.1.2

end
end Three.PlaneRead
