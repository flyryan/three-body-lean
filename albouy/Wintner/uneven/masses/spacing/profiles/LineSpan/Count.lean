module

public import LineSpan.Law
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section
noncomputable section
namespace LineSpan
open scoped Matrix Classical
open LineJet LineJet.Expr


/-- With the edge data fixed, collect the possible multiplier, pitch
and final squared height of any coplanar motion. -/
def Accepts (E : Env) (a p w : ℝ) : Prop :=
  a≠0 ∧ ∃ (s : Data) (x : Positions), Ready (set E a p w) studyHalf s ∧ Law s x

variable {E : Env} {d n : ℕ} {q : Expr}

lemma bound (lead : val (edge E 0 0) q≠0) (u : lifted studyHalf n pt wt d q=true) :
    ∃ R : Finset ℝ,R.card≤d ∧ ∀ a p w,Accepts E a p w →
      a∈R ∧ p=slope E a ∧ w=width E a := by
  obtain ⟨h,f,⟨P,i,k,e⟩,g⟩:=lifted_correct (track E) u
  have pos : P≠0:=by intro j;rw [j,Polynomial.coeff_zero] at k;exact lead k.symm
  refine ⟨P.roots.toFinset,P.roots.toFinset_card_le.trans
    ((Polynomial.card_roots' P).trans i),?_⟩
  rintro a p w ⟨b,s,x,z,t⟩
  have j:=pitch_law z t b
  have l:=width_law z t b
  refine ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots pos).mpr ?_),j,l⟩
  rw [j,l] at z
  have y:=zero_row z t h 0 0
  change val (path E a) _=0 at y
  rw [g] at y
  exact (e _).trans ((mul_eq_zero.mp y).resolve_left b)

end LineSpan
