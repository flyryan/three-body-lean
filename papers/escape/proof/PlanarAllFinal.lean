import PlanarAllMotion

/-! All autonomous equations for almost every set of six readings, at every planar level. -/
namespace Three.PlanarAll
noncomputable section
open RealPhase RealPhase.Data Symmetry Window LevelList PlaneGap PlaneRead Filter Topology
variable {m : Data} {h : ℝ} {ℓ n : V ℝ} {A : Frame.Axes n} {f g : Phase} {r : Snapshot} {j d : ℕ} {ι : Type} {I : Set ℝ} {Q V₀ : ℝ → Triple} {s : ℝ}

def Physical (m : Data) (h : ℝ) (ℓ n : V ℝ) (r : Snapshot) :=
  compatible n ℓ ∧ r ∈ slice m h ℓ n ∧
  (∃ I Q V₀, (0:ℝ) ∈ I ∧ (Q 0,V₀ 0) = r ∧ m.CartesianMotion I Q V₀) ∧
  (∀ {I Q V₀ s}, m.CartesianMotion I Q V₀ → s ∈ I → (Q s,V₀ s) = r →
    Trace.arc I Q V₀ ⊆ slice m h ℓ n ∧
    equationsOf (Trace.arc I Q V₀) = equationsOf (slice m h ℓ n) ∧
    cartEquations (Trace.arc I Q V₀) = cartEquations (slice m h ℓ n) ∧
    positionEquations (Trace.arc I Q V₀) = positionEquations (slice m h ℓ n)) ∧
  ∀ S : Set Snapshot, r ∈ S → m.Persists S → m.algebraicOnEnergy h S → slice m h ℓ n ⊆ S

theorem physical (l : compatible n ℓ) (p : complete m h ℓ n r) : Physical m h ℓ n r := by
  obtain ⟨I,Q,V₀,z,x,y,d⟩ := m.local_existence p.1.1.1
  exact ⟨l,p.1,⟨I,Q,V₀,z,Prod.ext x y,d⟩,fun u j e => on_motion p u j e,
    fun _ a u c => contains p a u c⟩

theorem equivalence (l : compatible n ℓ) : Physical m h ℓ n r ↔ complete m h ℓ n r := by
  refine ⟨fun p => ⟨p.2.1,?_⟩,physical l⟩
  obtain ⟨I,Q,W,j,e,a⟩ := p.2.2.1
  have k := (p.2.2.2.1 a j e).2.1
  rwa [Trace.exact_ideal a j,e] at k

theorem typical_launch (m : Data) (h : ℝ) (l : compatible n ℓ) (A : Frame.Axes n) :
    widespread m h ℓ A (Physical m h ℓ n) :=
  typical.mono (all_degrees m h l A) fun _ v r t => physical l (v r t)

theorem prescribed (m : Data) (h : ℝ) (l : compatible n ℓ) (A : Frame.Axes n) :
    (∃ z, {w | ∃ r, lift m h ℓ A w r} ∈ 𝓝 z) ∧
    widespread m h ℓ A (Physical m h ℓ n) := by
  obtain ⟨z,k⟩ := room m h l A
  exact ⟨⟨z,Filter.mem_of_superset k (fun _ v => realized l v)⟩,typical_launch m h l A⟩

theorem choose (m : Data) (h : ℝ) (l : compatible n ℓ) :
    ∃ r, Restriction.area r ≠ 0 ∧ Physical m h ℓ n r := by
  obtain ⟨A⟩ := Frame.axes n
  obtain ⟨w,r,k,v⟩ := meets l (typical_launch m h l A)
  exact ⟨r,triangle k,v⟩

theorem dense (m : Data) (h : ℝ) (l : compatible n ℓ) :
    equationsOf {r | Physical m h ℓ n r} = equationsOf (slice m h ℓ n) := by
  obtain ⟨A⟩ := Frame.axes n
  have e : {r | Physical m h ℓ n r} = {r ∈ slice m h ℓ n | Physical m h ℓ n r} :=
    Set.ext fun _ => ⟨fun t => ⟨t.2.1,t⟩,fun t => t.2⟩
  rw [e,PlaneRead.dense l (typical_launch m h l A)]

end
end Three.PlanarAll
