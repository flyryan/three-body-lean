import PoleFlatClock

/-! Time provides no new polynomial relation on a determining arc in a prescribed plane. -/
namespace Three.PoleFlat
noncomputable section
open Filter Topology PoleClock PoleEllipse PoleChart
open RealPhase RealPhase.Data PlaneGap PoleTime
variable {m : Data} {h : ℝ} {L l : V ℝ} {r : Snapshot}
variable {I : Set ℝ} {Q W : ℝ → Triple} {s : ℝ}


theorem same (a : PlaneGap.compatible l L) (u : m.CartesianMotion I Q W)
    (k : s ∈ I) (y : (Q s,W s) ∈ slice m h L l) :
    Determines I Q W (slice m h L l) ↔ PlanarAll.Physical m h L l (Q s,W s) := by
  have i : Trace.arc I Q W ⊆ slice m h L l := by
    rintro _ ⟨t,b,rfl⟩
    exact (PlaneGap.properties m h a).1 u k b y
  rw [explicit u i (fun _ e => e.1.1) (no_clock m h a),Trace.exact_ideal u k,
      PlanarAll.equivalence a]
  exact ⟨fun v => ⟨y,v⟩,fun v => v.2⟩

def Timed (m : Data) (h : ℝ) (L l : V ℝ) (r : Snapshot) :=
  PlaneGap.compatible l L ∧ r ∈ slice m h L l ∧
  (∃ I Q W, (0:ℝ) ∈ I ∧ (Q 0,W 0) = r ∧ m.CartesianMotion I Q W) ∧
  ∀ ⦃I Q W s⦄, m.CartesianMotion I Q W → s ∈ I → (Q s,W s) = r →
    Determines I Q W (slice m h L l)

theorem equivalent : Timed m h L l r ↔ PlanarAll.Physical m h L l r := by
  constructor
  · rintro ⟨a,y,⟨_,_,_,k,rfl,u⟩,b⟩
    exact (same a u k y).mp (b u k rfl)
  intro c
  refine ⟨c.1,c.2.1,c.2.2.1,?_⟩
  rintro I Q W s u k rfl
  exact (same c.1 u k c.2.1).mpr c

theorem prescribed (m : Data) (h : ℝ) (a : PlaneGap.compatible l L) (A : Frame.Axes l) :
    (∃ z, {w | ∃ r, PlaneRead.lift m h L A w r} ∈ 𝓝 z) ∧
    PlaneRead.widespread m h L A (Timed m h L l) := by
  have j : Timed m h L l = PlanarAll.Physical m h L l := funext fun _ => propext equivalent
  rw [j]
  exact PlanarAll.prescribed m h a A

theorem choose (m : Data) (h : ℝ) (a : PlaneGap.compatible l L) :
    ∃ r, Restriction.area r ≠ 0 ∧ Timed m h L l r := by
  obtain ⟨r,b,c⟩ := PlanarAll.choose m h a
  exact ⟨r,b,equivalent.mpr c⟩

/-- For every plane and every compatible angular vector, including zero, one
ordinary arc determines the polynomial laws in time and the Cartesian state. -/
theorem ordinary (m : Data) (h : ℝ) (L : V ℝ) (a : l ≠ 0) :
    (∃ I Q W, m.CartesianMotion I Q W ∧ (0:ℝ) ∈ I ∧
       Restriction.area (Q 0,W 0) ≠ 0 ∧ (Q 0,W 0) ∈ slice m h L l ∧
      ∀ F : Sampled.Poly 1,
        (∀ t ∈ I, Sampled.point t (fun _ => (Q t,W t)) F = 0) ↔
        ∀ u : ℝ, ∀ r ∈ slice m h L l, Sampled.point u (fun _ => r) F = 0) ↔ l ×₃ L = 0 := by
  constructor
  · rintro ⟨_,_,_,_,_,_,k,_⟩
    exact (compatible.of_point a k).2
  intro b
  obtain ⟨_,j,_,v,⟨I,Q,W,y,rfl,u⟩,d⟩ := choose m h (l:=l) (L:=L) ⟨a,b⟩
  exact ⟨I,Q,W,u,y,j,v,d u y rfl⟩

end
end Three.PoleFlat
