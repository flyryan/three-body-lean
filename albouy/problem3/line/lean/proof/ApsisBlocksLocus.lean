import ApsisBlocksClosed

/-! Both an entire Euler shape and one prescribed eccentricity on that shape are cut out by phase identities. -/
namespace Three.ApsisBlocks
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Ruler Axial ApsisEnergy
variable {m : Data} {h t : ℝ} {ℓ B : V ℝ} {b r : Snapshot} {S T : Set Snapshot}
  {G : Set (Set Snapshot)}


def part (m : Data) (t h : ℝ) (ℓ B : V ℝ) :=
  {b | b∈ApsisEnergy.locus m t h ℓ ∧ apsis m t b=B}

lemma column (d : equationsOf S ≤ RingHom.ker (observe (relative b)))
    (v : m.Valid b) (s : ∀ r∈S, m.Valid r)
    (q : Idx → Phase) (P : Snapshot → Point)
    (read : ∀ r, m.Valid r → observe (relative r) ∘ q=P r)
    (u : ∀ r∈S, y (P r)=t • x (P r)) :
    y (P b)=t • x (P b) := by
  rw [←read _ v]
  funext j
  have k : q (.inr j)-sc t*q (.inl j)∈equationsOf S := by
    rintro _ ⟨r,i,rfl⟩
    rw [map_sub,map_mul,read_scalar (s _ i)]
    have z := u r i
    rw [←read _ (s _ i)] at z
    exact sub_eq_zero.mpr (congrFun z j)
  have h := d k
  rw [RingHom.mem_ker,map_sub,map_mul,read_scalar v] at h
  exact sub_eq_zero.mp h

lemma whole : determined m (ApsisEnergy.locus m t h ℓ) := by
  intro b v d
  have s : ApsisEnergy.locus m t h ℓ ⊆ m.shell h ℓ := fun _ i => i.1
  have z : ∀ r∈ApsisEnergy.locus m t h ℓ, m.Valid r := fun _ i => (s i).1
  exact ⟨(Frame.level_zero v).mp ((level_below s).trans d),
    column d v z position (fun r => r.1.pair) (fun _ e => read_q e) (fun _ i => i.2.pos),
    column d v z velocity (fun r => r.2.pair) (fun _ e => read_v e) (fun _ i => i.2.vel),
    column d v z (m.derivative ∘ velocity) (fun r => (m.acceleration r.1).pair)
      (fun _ e => read_a e) (fun _ i => i.2.acc)⟩

lemma point : determined m (part m t h ℓ B) := by
  intro b v d
  have j : b∈ApsisEnergy.locus m t h ℓ := by
    apply whole b v
    exact fun _ k => d (by
      rintro _ ⟨r,i,rfl⟩
      exact k _ (Set.mem_image_of_mem _ i.1))
  refine ⟨j,?_⟩
  rw [apsis,←LineKepler.read_A v]
  funext i
  have q : LineKepler.A (μ m t) i-sc (B i)∈equationsOf (part m t h ℓ B) := by
    rintro _ ⟨r,k,rfl⟩
    rw [map_sub,read_scalar k.1.1.1]
    exact sub_eq_zero.mpr (congrFun ((LineKepler.read_A k.1.1.1 _).trans k.2) i)
  have k := d q
  rw [RingHom.mem_ker,map_sub,read_scalar v] at k
  exact sub_eq_zero.mp k

end
end Three.ApsisBlocks
