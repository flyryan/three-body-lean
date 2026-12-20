import EndGeneratorSlope

/-! First change of an end generator along any varying launch. -/
namespace Three.EndGenerator
noncomputable section
open RealPhase PathForce TailChart LaunchChart MassForm FreeTangent FreeImpulse Filter Topology
variable {m : Data} {σ s k : ℝ} {x y z p : State} {h : ℝ → State}


theorem X_rate (m : Data) (u : HasDerivAt h z 0) (f : Apart (h 0).2) :
    HasDerivAt (fun t => X m (h t)) (DX m (h 0) z) 0 :=
  (vary m (snd_rate u) f).prodMk (hasDerivAt_const (0:ℝ) (0:Point))

theorem one_factor {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {x : E} (d : HasDerivAt f x 0) :
    HasDerivAt (fun t => t • f t) (f 0) 0 := by
  have a := (hasDerivAt_id' (0:ℝ)).smul d
  rw [zero_smul,zero_add,one_smul] at a
  exact a

theorem correction_rate (P : Portal m σ x) (s : σ^2=1) (f : Clear x)
    (r : h 0=x) (v : HasDerivAt h z 0) :
    HasDerivAt (fun t => t • fderiv ℝ P.c (t,h t) (0,X m (h t)))
      (fderiv ℝ (first m σ) x (X m x)) 0 := by
  let b : ℝ → Bundle := fun t => (t,h t)
  have d : HasDerivAt b ((1:ℝ),z) 0 := (hasDerivAt_id' 0).prodMk v
  have j := P.anaC.fderiv
  have o : b 0=(0,x) := by simp [b,r]
  rw [←o] at j
  have l := j.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 d
  have a : Apart (h 0).2 := by rw [r]; exact f.1
  have w : HasDerivAt (fun t => ((0,X m (h t)) : Bundle)) (0,DX m (h 0) z) 0 :=
    (hasDerivAt_const (0:ℝ) (0:ℝ)).prodMk (X_rate m v a)
  have g := one_factor (l.clm_apply w)
  change HasDerivAt (fun t => t • fderiv ℝ P.c (t,h t) (0,X m (h t)))
    (fderiv ℝ P.c (b 0) (0,X m (h 0))) 0 at g
  rwa [o,r,first_slope P s f] at g

def response (m : Data) (σ : ℝ) (x z : State) :=
  DX m x (z - first m σ x) + fderiv ℝ (first m σ) x (X m x)

theorem slope_rate (P : Portal m σ x) (s : σ^2=1) (f : Clear x)
    (r : h 0=x) (v : HasDerivAt h z 0) :
    HasDerivAt (fun t => slope P (t,h t)) (response m σ x z) 0 := by
  let u : ℝ → State := fun t => P.W (t,h t)
  have d : HasDerivAt u (z-first m σ x) 0 := W_path P r v
  have a : u 0=x := by simp [u,r,P.W0]
  have n : Apart (u 0).2 := by rw [a]; exact f.1
  have j := X_rate m d n
  rw [a] at j
  exact j.add (correction_rate P s f a d)

end
end Three.EndGenerator
