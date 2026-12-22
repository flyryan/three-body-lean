import IsoJetsFour

/-! A test at one physical state forces a persistent symmetry at any angular momentum. -/
namespace Three.IsoJets
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Symmetry
variable {A : Type} [CommRing A] {D : A → A} {P : Ideal A} {n : ℕ} {x y : A}


variable {m : Data} {t : Edge} {r q : Snapshot}

theorem all_orders (v : m.Valid r) (a : twin m t=Jacobi.opposite m (Axial.right t))
    (o : orthogonal t r) (n : ℕ) : Four t (evaluate m r n) := by
  have u:=(reading v t).mpr o
  induction n with
  | zero => exact ⟨initial u.xy,initial u.uy,initial u.xv,initial u.uv⟩
  | succ n ih=>exact advance v a u ih

lemma forever {f : Phase} (b : ∀ n,evaluate m r n f=0) : f∈Trace.ideal m r :=
  fun n=>read_zero.mp (b n) n le_rfl

theorem stays (v : m.Valid r) (a : twin m t=Jacobi.opposite m (Axial.right t))
    (o : orthogonal t r) (i : q∈hull m r) : orthogonal t q := by
  have e:=all_orders v a o
  apply (reading i.1 t).mp
  exact ⟨i.2 (forever (fun n=>(e n).xy)),i.2 (forever (fun n=>(e n).uy)),
    i.2 (forever (fun n=>(e n).xv)),i.2 (forever (fun n=>(e n).uv))⟩

theorem matching (v : m.Valid r) (a : twin m t=Jacobi.opposite m (Axial.right t))
    (o : orthogonal t r) : Match m t (hull m r) := by
  have b : rootVar (Axial.left t)-rootVar (Axial.right t)∈Trace.ideal m r :=
    forever fun n=>by rw [map_sub,same v (all_orders v a o n).xy,sub_self]
  have d (q) (i : q∈hull m r) :
      RealPhase.dist q.1.pair (Axial.left t)=RealPhase.dist q.1.pair (Axial.right t) := by
    have y := i.2 b
    rwa [RingHom.mem_ker,map_sub,Jacobi.root_value i.1,Jacobi.root_value i.1,sub_eq_zero] at y
  have k : r∈m.shell (m.energy r.1 r.2) (m.angular r.1 r.2):=⟨v,rfl,rfl⟩
  exact ⟨a,d,equal_rates (level k) (persistent m r) d⟩

theorem from_state {h : ℝ} (v : r∈m.shell h 0) (a : Match m t {r}) :
    Match m t (hull m r) :=
  matching v.1 a.mass (a.orthogonal (Set.singleton_subset_iff.mpr v) (Set.mem_singleton _))

theorem through_state {h : ℝ} (v : r∈m.shell h 0) :
    m.isosceles (hull m r) ↔ m.isosceles {r} := by
  rw [Axial.choose,Axial.choose]
  constructor
  · rintro ⟨t,a⟩
    have i : ({r} : Set Snapshot)⊆hull m r:=Set.singleton_subset_iff.mpr (seed v.1)
    exact ⟨t,a.mass,fun q k=>a.dist _ (i k),fun q k=>a.rate _ (i k)⟩
  rintro ⟨t,a⟩
  exact ⟨t,from_state v a⟩

end
end Three.IsoJets
