import OrientSpin

/-! Newtonian acceleration and ordinary trajectories commute with a common plane reflection. -/
namespace Three.Orient
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction SpanSpace SpinEnergy Filter Topology
variable {m : Data} {r z : Snapshot} {n x y : V ℝ} {I : Set ℝ} {Q W : ℝ → Triple} {s t : ℝ} {k : ℕ} {c : Fin k → ℝ} {D : Set ℝ}


theorem mirror_neg (n x : V ℝ) : mirror n (-x) = -(mirror n x) := by
  simpa only [neg_one_smul] using mirror_smul n (-1) x

theorem pull (m : Data) (n : V ℝ) (y : V ℝ) (a : ℝ) :
    m.pull a (mirror n y) = mirror n (m.pull a y) := by
  simp only [Data.pull,len,mirror_dot,mirror_smul]

theorem force (m : Data) (n : V ℝ) (q : Triple) :
    m.acceleration (swap n q) = swap n (m.acceleration q) := by
  simp only [Data.acceleration,SpanSpace.swap,←mirror_sub,pull,mirror_neg,←mirror_add]

theorem vec_rate (n : V ℝ) {f : ℝ → V ℝ}
    (u : ∀ i, HasDerivAt (fun s => f s i) (x i) t) (j : Fin 3) :
    HasDerivAt (fun s => mirror n (f s) j) (mirror n x j) t := by
  have b : HasDerivAt (fun s => n ⋆₃ f s) (n ⋆₃ x) t :=
    (((u 0).const_mul (n 0)).add ((u 1).const_mul (n 1))).add ((u 2).const_mul (n 2))
  exact (u j).sub (((b.const_mul 2).div_const (n ⋆₃ n)).mul_const (n j))

theorem rate (n : V ℝ) {p : Triple} (u : TripleRate Q p t) :
    TripleRate (swap n ∘ Q) (swap n p) t :=
  ⟨vec_rate n (f:=fun t => (Q t).a) u.a,vec_rate n (f:=fun t => (Q t).b) u.b,
    vec_rate n (f:=fun t => (Q t).c) u.c⟩

theorem motion (n : V ℝ) (u : m.CartesianMotion I Q W) :
    m.CartesianMotion I (swap n ∘ Q) (swap n ∘ W) := by
  refine ⟨u.op,u.interval,fun t h => (SpanSpace.valid (m:=m) (r:=(Q t,W t)) n
    ⟨u.apart t h,u.center t h,u.velocity t h⟩).1,
    fun t h => SpanSpace.center n (u.center t h),fun t h => SpanSpace.center n (u.velocity t h),
    fun t h => rate n (u.first t h),?_⟩
  intro t h
  rw [Function.comp_apply,force]
  exact rate n (u.second t h)

end
end Three.Orient
