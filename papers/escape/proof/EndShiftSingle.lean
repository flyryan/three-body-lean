import EndShiftLevel

/-! No additional lifted or Cartesian polynomial equation on a common physical interval. -/
namespace Three.EndShift
noncomputable section
open RealPhase RealPhase.Data Sampled MvPolynomial Filter Topology Set LogShear Real
variable {n : ℕ} {I J : Set ℝ} {p v q w : ℝ → Triple} {s t b σ : ℝ} {m : Data} {c : Fin n → ℝ} {f g u h : ℝ → ℝ} {r z : Snapshot}

variable {E : ℝ} {L : V ℝ}

theorem single (a : m.CartesianMotion I p v) (j : s∈I)
    (k : (p s,v s)∈m.shell E L) (d : Patch.family (reachable m (p s,v s))) :
    equationsOf (Trace.arc I p v) = equationsOf (m.shell E L) ∧
    cartEquations (Trace.arc I p v) = cartEquations (m.shell E L) := by
  have b : Trace.arc I p v ⊆ m.shell E L := by
    rintro _ ⟨t,i,rfl⟩
    exact (m.shell_real E L).2.1 a j i k
  have e : equationsOf (Trace.arc I p v) = equationsOf (m.shell E L) := by
    refine le_antisymm ?_ (fun _ l _ x => l _ (Set.image_mono b x))
    intro f y
    let c : Fin 1 → ℝ := fun _ => 1
    have u : holds m c (Sampled.lift 0 f) (p s,v s) := by
      apply (criterion a j).mpr
      intro t i
      have w : readings p v s c t 0 ∈ Trace.arc I p v := Trace.holds (i 0)
      rw [watch,read 0 _ (b w).1]
      exact y _ (Set.mem_image_of_mem _ w)
    have g := extend (level k) d (fun _ z => (common z (c:=c) (fun _ => zero_lt_one) _).mp u)
    rintro _ ⟨x,l,rfl⟩
    have q : point (n:=1) 0 (fun _ => x) (Sampled.lift 0 f)=0 := g x l 0
    rwa [read (m:=m) _ _ l.1] at q
  refine ⟨e,?_⟩
  rw [cart_comap (Trace.valid a),cart_comap (m:=m) (shell_valid (h:=E) (ℓ:=L)),e]

end
end Three.EndShift
