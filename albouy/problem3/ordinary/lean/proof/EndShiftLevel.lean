import EndShiftMoves

/-! The end changes stay on the physical level as a consequence of the transfer itself. -/
namespace Three.EndShift
noncomputable section
open RealPhase RealPhase.Data Sampled MvPolynomial Filter Topology Set LogShear Real
variable {n : ℕ} {I J : Set ℝ} {p v q w : ℝ → Triple} {s t b σ : ℝ} {m : Data} {c : Fin n → ℝ} {f g u h : ℝ → ℝ} {r z : Snapshot}

variable {E : ℝ} {L : V ℝ}

lemma level_equation (k : r∈m.shell E L) (d : z∈reachable m r)
    (f : Phase) (j : ∀ x∈m.shell E L, observe (relative x) f=0) :
    observe (relative z) f=0 := by
  obtain ⟨I,p,v,y,a,b,w⟩ := m.local_existence k.1
  have u : (p 0,v 0)=r := Prod.ext a b
  let c : Fin 1 → ℝ := fun _ => 1
  have l : holds m c (Sampled.lift 0 f) r := by
    rw [←u]
    apply (criterion w y).mpr
    intro t i
    have y₀ : (p 0,v 0)∈m.shell E L := u.symm ▸ k
    have x : readings p v 0 c t 0 ∈ m.shell E L :=
      (m.shell_real E L).2.1 w y (i 0) y₀
    rw [watch,read 0 _ x.1]
    exact j _ x
  have q := (common d (c:=c) (fun _ => zero_lt_one) _).mp l
  have g : point (n:=1) 0 (fun _ => z) (Sampled.lift 0 f)=0 := q 0
  rwa [read (m:=m) _ _ (regular d k.1)] at g

theorem level (k : r∈m.shell E L) : reachable m r ⊆ m.shell E L := by
  intro z d
  apply (Frame.level_zero (regular d k.1)).mp
  intro f j
  apply RingHom.mem_ker.mpr
  exact level_equation k d f fun _ x => RingHom.mem_ker.mp (point_on x j)

lemma here (m : Data) (r : Snapshot) : r∈reachable m r :=
  Relation.EqvGen.refl _

end
end Three.EndShift
