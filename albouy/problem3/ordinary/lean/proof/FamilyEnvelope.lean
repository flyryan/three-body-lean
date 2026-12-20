import FamilySweep

/-! Every prime preserved family at zero angular momentum has a
canonical rotation-stable enlargement by at most three dimensions.
The construction includes permanently collinear families. -/
namespace Three.RealPhase.Data.Family
noncomputable section
open Restriction

structure Envelope (m : Data) (h : ℝ) (S T : Set Snapshot) : Prop
    extends Step m h 0 S T 3 where
  stable : rotations m T
  universal : greatest m S T

variable {m : Data} {h : ℝ} {S T U : Set Snapshot}

theorem Envelope.smallest (e : Envelope m h S T) (i : S ⊆ U)
    (v : U ⊆ m.shell h 0) (b : m.algebraicOnEnergy h U) (z : rotations m U) : T ⊆ U := by
  have t := e.universal _ (antitone i) z
  intro x k
  have u : x∈locus m U := ⟨(e.level k).1,t.trans (vanishes k)⟩
  rwa [equal v b] at u

theorem Envelope.unique (e : Envelope m h S T) (f : Envelope m h S U) : T=U :=
  Set.Subset.antisymm (e.smallest f.sub f.level f.closed f.stable)
    (f.smallest e.sub e.level e.closed e.stable)

theorem envelope (s : S ⊆ m.shell h 0) (p : (cartEquations S).IsPrime)
    (u : m.Persists S) : ∃! T, Envelope m h S T := by
  choose D a using fun i : Fin 3 => m.spin (unit i)
  obtain ⟨X,x,i⟩ := step (a 0) s (cross_zero _) p u
  obtain ⟨Y,y,j⟩ := step (a 1) x.level (cross_zero _) x.prime x.persists
  obtain ⟨T,t,k⟩ := step (a 2) y.level (cross_zero _) y.prime y.persists
  have b := (x.trans y).trans t
  rw [show (1:ℕ∞)+1+1=3 by norm_num] at b
  have f : equationsOf T=Axes.all a (equationsOf S) := by rw [k,j,i];rfl
  have e : Envelope m h S T := by
    refine ⟨b,?_,?_⟩
    · intro ω Z r
      rw [f]
      exact Axes.closed a _ r
    intro I l z
    rw [f]
    exact Axes.largest a l z
  exact ⟨T,e,fun _ g => Envelope.unique g e⟩

lemma Envelope.free (e : Envelope m h S T) (n : ∃ r∈S, area r≠0) : ¬planeRelation T := by
  obtain ⟨r,k,w⟩ := n
  have l := e.sub k
  have g : Preserved m h T := ⟨e.level,e.prime,⟨r,l,w⟩,e.persists⟩
  intro b
  by_cases y : onePlane T
  · obtain ⟨ω,v,z⟩ := perpendicular (area r)
    obtain ⟨D,a⟩ := m.spin ω
    exact unstable_fixed e.level a l w y v z (e.stable ω D a)
  obtain ⟨ω,_,z,x,j,d⟩ := choose_axis e.level e.prime l w y
  obtain ⟨D,a⟩ := m.spin ω
  exact cannot_turn g a b l w z j d (e.stable ω D a)

end
end Three.RealPhase.Data.Family
