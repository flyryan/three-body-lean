import TailPairFinal

/-! End parameters adapted to finite Cauchy data on a collision-free free line. -/
namespace Three.LaunchChart
noncomputable section
open RealPhase PathForce TailKernel TailChart TailFlight TailPair Filter Topology
variable {m : Data} {σ k d ν : ℝ} {x y p : State} {H : Track}

abbrev Bundle := ℝ × State

def Clear (p : State) := Apart p.2 ∧ ∀ t : ℝ, Apart (p.1 + t • p.2)

def top (σ : ℝ) (p : State) := σ • p.2
def base (σ : ℝ) (p : State) := p.1 - (4:ℝ) • top σ p
def source (σ : ℝ) (z : Bundle) : Params := (z.1, top σ z.2, base σ z.2)

theorem sign_ne (s : σ^2=1) : σ≠0 := fun h => by simp [h] at s

theorem sign_cases (s : σ^2=1) : σ=1 ∨ σ= -1 := by
  apply eq_or_eq_neg_of_sq_eq_sq
  simpa using s

theorem oriented (s : σ^2=1) (m : Data) (p : State) :
    A m (top σ p) = σ • A m p.2 := by
  rcases sign_cases s with rfl|rfl
  · simp [top]
  · simp [top, PathForce.odd]

theorem Clear.free (c : Clear p) (e : σ^2=1) : TailChart.Free (top σ p) (base σ p) := by
  intro r
  by_cases h : (r:ℝ)=0
  · simp only [h,zero_pow (by decide : 2≠0),zero_smul,add_zero]
    exact apart_smul (sign_ne e) c.1
  let t := σ / (r:ℝ)^2 - 4*σ
  have j : top σ p + (r:ℝ)^2 • base σ p = (r:ℝ)^2 • (p.1 + t • p.2) := by
    funext i
    simp only [base,top,t,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    field_simp
    ring
  rw [j]
  exact apart_smul (pow_ne_zero _ h) (c.2 _)

theorem top_at {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {x : Y} {f : Y → State} (h : AnalyticAt ℝ f x) (σ : ℝ) :
    AnalyticAt ℝ (fun y => top σ (f y)) x := by
  have c : AnalyticAt ℝ (fun _ : Y => σ) x := analyticAt_const
  exact c.smul (analyticAt_snd.comp h)

theorem source_at (σ : ℝ) (x : Bundle) : AnalyticAt ℝ (source σ) x := by
  have j : AnalyticAt ℝ (fun z : Bundle => top σ z.2) x := top_at analyticAt_snd σ
  have l : AnalyticAt ℝ (fun z : Bundle => z.2.1) x := analyticAt_fst.comp analyticAt_snd
  have c : AnalyticAt ℝ (fun _ : Bundle => (4:ℝ)) x := analyticAt_const
  exact analyticAt_fst.prod (j.prod (l.sub (c.smul j)))

end
end Three.LaunchChart
