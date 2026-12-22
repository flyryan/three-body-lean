import ExitTransferExchange

/-! Relative squared distances are phase observations. -/
namespace Three.ExitTransfer
noncomputable section
open RealPhase
open Filter Topology Set PathForce TailKernel TailChart TailFlight TailPair LaunchChart ExitPlane ExitEntry ExitSpeed RealPhase.Data
variable {v b q : Point} {m : Data} {δ g s t T : ℝ} {H : Track} {f : MvPolynomial Edge ℝ}
  {x : State} {I : Set ℝ} {z : ℝ → State} {P : Phase}


open MvPolynomial

def readSides : MvPolynomial Edge ℝ →+* Phase :=
  eval₂Hom sc RealPhase.Data.Radial.side

lemma distances (q : Point) (i : Edge) : RealPhase.dist q i ^ 2 = ImpulseSieve.speed q i := by
  rw [pow_two,dist_sq,square_at];rfl

lemma reading (c : m.Motion I z) (i : s∈I) (f : MvPolynomial Edge ℝ) :
    observe (z s) (readSides f)=eval (ImpulseSieve.speed (z s).1) f := by
  have k := Trace.valid c.lift _ (Trace.holds i)
  induction f using MvPolynomial.induction_on with
  | C x =>
    have p := read_scalar k x
    rw [readSides,eval₂Hom_C,eval_C]
    simpa only [relative,body_pair,Prod.mk.eta] using p
  | add f g p q=>rw [map_add,map_add,p,q,map_add]
  | mul_X f j p =>
    have a := RealPhase.Data.Radial.side_read k j
    rw [map_mul,map_mul,p,map_mul,eval_X]
    rw [readSides,eval₂Hom_X']
    simp only [relative,body_pair,Prod.mk.eta,RealPhase.Data.Radial.squares,distances] at a
    rw [a]

def identity (I : Set ℝ) (z : ℝ→State) (f : MvPolynomial Edge ℝ) :=
  ∀ u∈I,eval (ImpulseSieve.speed (z u).1) f=0

theorem match_state (c : m.Motion I z) (i : s∈I) {J : Set ℝ} {y : ℝ→State}
    (w : m.Motion J y) (j : t∈J) (a : z s=y t) (l : identity I z f) : identity J y f := by
  intro u k
  rw [←reading w k]
  exact exchange c i w j a (fun v r=>by rw [reading c r,l v r]) u k

end
end Three.ExitTransfer
