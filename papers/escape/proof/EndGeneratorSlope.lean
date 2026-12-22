import EndGeneratorChart

/-! The derivative of an offset change through a physical chart. -/
namespace Three.EndGenerator
noncomputable section
open RealPhase PathForce TailChart LaunchChart MassForm FreeTangent FreeImpulse Filter Topology
variable {m : Data} {σ s k : ℝ} {x y z p : State} {h : ℝ → State}


def translate (m : Data) (x : State) (s : ℝ) := shiftBy m s x

theorem translate_rate (m : Data) (x : State) :
    HasDerivAt (translate m x) (X m x) 0 := by
  have d : HasDerivAt (fun s : ℝ => x.1+s • A m x.2) (A m x.2) 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const (A m x.2)).const_add x.1
  exact d.prodMk (hasDerivAt_const (0:ℝ) x.2)

theorem first_slope (P : Portal m σ x) (s : σ^2=1) (f : Clear x) (z : State) :
    fderiv ℝ P.c (0,x) (0,z)=fderiv ℝ (first m σ) x z := by
  let u : ℝ → State := fun t => x+t • z
  have a : u 0=x := by simp [u]
  have d : HasDerivAt u z 0 := travel x z
  let b : ℝ → Bundle := fun t => (0,u t)
  have v : HasDerivAt b (0,z) 0 := (hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk d
  have g : b 0=(0,x) := by simp [b,a]
  have j := P.anaC
  have k := first_at m s f
  rw [←g] at j
  rw [←a] at k
  have l := j.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 v
  have r := k.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 d
  rw [g] at l
  rw [a] at r
  have n : Tendsto u (𝓝 0) (𝓝 x) := a ▸ d.continuousAt
  exact l.unique (r.congr_of_eventuallyEq (n.eventually (same P)))

def slide (P : Portal m σ x) (k : ℝ) (s : ℝ) (p : State) :=
  forward P.c (k,shiftBy m s (P.W (k,p)))

def slope (P : Portal m σ x) (z : Bundle) :=
  X m (P.W z) + z.1 • fderiv ℝ P.c (inverse P z) (0,X m (P.W z))

theorem slide_slope (P : Portal m σ x) :
    ∀ᶠ z in 𝓝 ((0,x) : Bundle), HasDerivAt (fun s => slide P z.1 s z.2) (slope P z) 0 := by
  have e : Tendsto (inverse P) (𝓝 ((0,x) : Bundle)) (𝓝 (0,x)) :=
    by simpa only [inverse_zero] using (inverse_at P).continuousAt.tendsto
  filter_upwards [e.eventually P.anaC.eventually_analyticAt] with z h
  let w : ℝ → Bundle := fun s => (z.1,translate m (P.W z) s)
  have g : w 0=inverse P z := by simp [w,translate,shift_zero,inverse]
  have f := translate_rate m (P.W z)
  have d : HasDerivAt w (0,X m (P.W z)) 0 := (hasDerivAt_const (0:ℝ) z.1).prodMk f
  rw [←g] at h
  have l := h.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 d
  rw [g] at l
  exact f.add (l.const_smul z.1)

end
end Three.EndGenerator
