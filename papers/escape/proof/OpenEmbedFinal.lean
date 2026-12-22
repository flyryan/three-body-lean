import OpenEmbedExact

/-! A nonzero relation on a late ray gives the same relation in the germ field. -/
namespace Three.OpenEmbed
noncomputable section
open Polynomial ZPlane LogPole LinePole LineValue LineTame LineChart LinePolynomial LineBranch LineConjugates ExitPulse ExitSeries ExitLift ExitAlphabet ExitFour
variable {K E : Type} [Field K] [Field E] [CharZero K] [CharZero E]
  {s x : E} {D : E → E} {i : K →+* E} {j : FieldOf K →+* E} {k : ℝ →+* K}
  {a b : Edge → ℝ} {r : Edge → E} {p : Expr}


open Filter Topology

theorem germ {y : ℝ → ℝ} {f : Polynomial (Polynomial ℝ)} (n : f≠0)
    (u : ∀ᶠ s in atTop, SampleSwap.read (SampleLimit.atClock s) (y s) f=0) :
    Rel ExitGerm.k ExitGerm.time (ExitGerm.put y) := by
  let e := Pi.constRingHom ℝ ℝ
  refine ⟨f,n,?_⟩
  rw [show atPair ExitGerm.k ExitGerm.time (ExitGerm.put y) =
    ExitGerm.put.comp (atPair e id y) from (track ExitGerm.put e id y).symm,RingHom.comp_apply]
  apply ExitGerm.equals (g:=0)
  filter_upwards [u] with s a
  have v := DFunLike.congr_fun (track (Pi.evalRingHom (fun _ : ℝ => ℝ) s) e id y) f
  exact v.trans a

end
end Three.OpenEmbed
