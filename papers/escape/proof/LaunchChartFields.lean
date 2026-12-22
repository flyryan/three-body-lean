import LaunchChartLine

/-! The Cauchy chart differs from the identity by k times a regular correction. -/
namespace Three.LaunchChart
noncomputable section
open RealPhase PathForce TailKernel TailChart TailFlight TailPair Filter Topology
variable {m : Data} {σ k d ν : ℝ} {x y p : State} {H : Track}


def half : J := ⟨1/2,by constructor <;> norm_num⟩

def correction (m : Data) (σ : ℝ) (p : State) (H : Track) : State :=
  let F := R m (top σ p) H
  let U := A m (top σ p)
  ((2*Real.log (1/2)) • U + (2:ℝ) • (P F (1/2) - (4:ℝ) • M F (1/2)),
    (-σ) • (((1/2:ℝ)^2) • U + (2:ℝ) • M F (1/2)))

def first (m : Data) (σ : ℝ) (p : State) : State :=
  correction m σ p (drive m 0 (top σ p) (base σ p))

def Realizes (m : Data) (σ : ℝ) (z : Bundle) (C : State) : Prop :=
  ∃ H, Sol m z.1 (top σ z.2) (base σ z.2) H ∧ correction m σ z.2 H=C

theorem entry_eq (s : σ^2=1) (m : Data) (k : ℝ) (p : State) (H : Track) :
    entry m k (top σ p) (base σ p) H σ = p + k • correction m σ p H := by
  apply Prod.ext
  · funext i
    simp only [entry,TailFlight.pos,TailFlight.tail,base,clock_zero,correction,Prod.fst_add,Prod.smul_fst,
      Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  · funext i
    simp only [entry,vel,clock_zero,correction,Prod.snd_add,Prod.smul_snd,
      Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul, top]
    linear_combination p.2 i * s

theorem Realizes.zero {C : State} (h : Realizes m σ (0,p) C) : C=first m σ p := by
  obtain ⟨H,g,rfl⟩ := h
  have u : H = drive m 0 (top σ p) (base σ p) := by simpa using g.eq
  rw [u]
  rfl

end
end Three.LaunchChart
