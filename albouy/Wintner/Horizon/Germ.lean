module

public import Horizon.Independent

@[expose] public section
noncomputable section
namespace Horizon
open Set Filter Topology Polynomial

open Four Tilt Finset
open scoped Matrix
variable {m : Label → ℝ} {u : Row Label ℝ} {x y z : V ℝ} {A : Kernel ℝ}
  {k : ℝ} {i j l o : Label} {g : Profile}

/-- This auxiliary parameter only encodes two rows by an affine function.
It does not describe physical time. -/
def parameter (C : Clock) : C.FieldAt :=
  C.val (fun t => t) (Eventually.of_forall fun _ => contDiffAt_id)

lemma parameter_one (C : Clock) : C.tick (parameter C)=1 :=
  Subtype.ext (C.tick_val (f:=fun t=>t) (g:=fun _=>1)
    (Eventually.of_forall fun _ => contDiffAt_id) (Eventually.of_forall fun a => hasDerivAt_id a))

lemma inert (C : Clock) (x : ℝ) : C.tick (C.embed x)=0 := C.constants x
lemma ordered (C : Clock) : StrictMono C.embed :=
  fun x y e => (C.raw_lt (f:=fun _=>x) (g:=fun _=>y)).mpr (Eventually.of_forall fun _ => e)

def line (C : Clock) (r t : ℝ) : C.FieldAt :=
  C.embed r + parameter C * C.embed t

lemma tick_line (C : Clock) (r t : ℝ) : C.tick (line C r t)=C.embed t := by
  rw [line,map_add,inert,C.tick.leibniz,inert,parameter_one]
  simp

lemma same_lines {C : Clock} {a b c d : ℝ} (e : line C a b=line C c d) : a=c ∧ b=d := by
  have t := congrArg C.tick e
  rw [tick_line,tick_line] at t
  have f := C.embed.injective t
  subst d
  exact ⟨C.embed.injective (add_right_cancel e),rfl⟩

def fixedB (C : Clock) (m : Label → ℝ) (y : V ℝ) (i : Label) := C.embed (beam m y i)
def sweep (C : Clock) (m : Label → ℝ) (x z : V ℝ) (i : Label) := line C (beam m x i) (beam m z i)

lemma const_motion (C : Clock) (a : Label → C.FieldAt) (e : ∀ i,a i∈still C.tick)
    (x : V ℝ) : C.tick (moment C.embed a x)=0 := by
  rw [moment,map_sum]
  refine sum_eq_zero ?_
  intro i _
  rw [C.tick.leibniz,inert,show C.tick (a i)=0 from e i,smul_zero,smul_zero,zero_add]

lemma sweep_sum (C : Clock) (a : Label → C.FieldAt) (m : Label→ℝ) (x z : V ℝ) :
    ∑ i,a i*sweep C m x z i = (∑ i,a i*fixedB C m x i)+
      parameter C*(∑ i,a i*fixedB C m z i) := by
  simp only [sweep,line,fixedB,mul_add,sum_add_distrib,mul_left_comm (a _) (parameter C),
    ←mul_sum]

end Horizon
