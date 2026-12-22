import NormalPoleFinal

/-! The four regular coordinates and their polynomial expressions along the line. -/
namespace Three.NormalRest
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane ImpulseSieve RealPhase.Data OpenReading OpenBarrier ImpulseGeometry ExitLine FlightSpin FlightLevel FlightAngle OpenImpulse OpenDirection ExitColumn ExitKernel ExitAngle NormalAxis NormalChart ExitWave NormalPull NormalDiff NormalModes NormalDrive NormalPole
variable {m : Data} {v q b x y : Point} {g d s t δ E : ℝ} {ℓ n : V ℝ} {r : Snapshot}
  {H : Track} {h : Params → Track} {i j : Edge} {z : V ℝ} {l k T R Z : ℝ} {X : ℝ → Point} {Y : Point} 

def Fits (v q : Point) (f : ℝ → ℝ) : Prop :=
  ∃ p : RadialForm.Expr, ∀ s,
    f s=RadialForm.read (RingHom.id ℝ) (s+center v q .x) (radius v q s .x) p

variable {a b₀ : ℝ → ℝ}

lemma const (v q : Point) (c : ℝ) : Fits v q (fun _=>c) :=
  ⟨MvPolynomial.C c,fun _=>by rw [RadialForm.read_C];rfl⟩

lemma Fits.add (u : Fits v q a) (j : Fits v q b₀) : Fits v q (fun s=>a s+b₀ s) := by
  obtain ⟨p,e⟩:=u
  obtain ⟨r,f⟩:=j
  exact ⟨p+r,fun s=>by dsimp only; rw [map_add,e s,f s]⟩

lemma Fits.mul (u : Fits v q a) (j : Fits v q b₀) : Fits v q (fun s=>a s*b₀ s) := by
  obtain ⟨p,e⟩:=u
  obtain ⟨r,f⟩:=j
  exact ⟨p*r,fun s=>by dsimp only; rw [map_mul,e s,f s]⟩

lemma Fits.sub (u : Fits v q a) (j : Fits v q b₀) : Fits v q (fun s=>a s-b₀ s) := by
  obtain ⟨p,e⟩:=u
  obtain ⟨r,f⟩:=j
  exact ⟨p-r,fun s=>by dsimp only; rw [map_sub,e s,f s]⟩

lemma Fits.neg (u : Fits v q a) : Fits v q (fun s=> -a s) := by
  obtain ⟨p,e⟩:=u
  exact ⟨-p,fun s=>by dsimp only; rw [map_neg,e s]⟩

lemma Fits.sq (u : Fits v q a) : Fits v q (fun s=>a s^2) := by
  obtain ⟨p,e⟩:=u
  exact ⟨p^2,fun s=>by dsimp only; rw [map_pow,e s]⟩

lemma Fits.div (u : Fits v q a) (c : ℝ) : Fits v q (fun s=>a s/c) := by
  simpa only [div_eq_mul_inv] using u.mul (const v q c⁻¹)

lemma coordinate (v q : Point) (j : Fin 4) :
    Fits v q (fun s=>RadialForm.data (s+center v q .x) (radius v q s .x) j) :=
  ⟨MvPolynomial.X j,fun _=>(RadialForm.read_X _ _ _ j).symm⟩
end
end Three.NormalRest
