module

public import Chords.Frame
public import Four.Physical

/-! To propagate constraints, compare z ⊕ z with z ⊕ Pz for one modified vector field. -/
@[expose] public section
noncomputable section
namespace Chords
open Tilt Four
open scoped Matrix
open Set Filter Topology
variable {ι : Type} {a b c d e f i j k l o : ι} {x y m : ι → ℝ}
  {q v : ℝ → Row ι ℝ} {I : Set ℝ} {s u : ℝ}


theorem invariant {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E} {z : ℝ → E} (P : E →L[ℝ] E)
    (o : IsOpen I) (c : IsPreconnected I)
    (h : ∀ t∈I, HasDerivAt z (F (z t)) t)
    (reg : ∀ t∈I, ContDiffAt ℝ 1 F (z t))
    (cl : ∀ x,P (F (P x))=F (P x))
    (hu : u∈I) (e : P (z u)=z u) :
    ∀ t∈I,P (z t)=z t := by
  let M := fun w : E × E => (F w.1,P (F w.1)+(F w.2-P (F w.2)))
  have ha (t) (ht : t ∈ I) :
      HasDerivAt (fun t => (z t,z t)) (M (z t,z t)) t := by
    simp only [M,add_sub_cancel]
    convert (h t ht).prodMk (h t ht) using 1
  have hb (t) (ht : t ∈ I) :
      HasDerivAt (fun t => (z t,P (z t))) (M (z t,P (z t))) t := by
    simp only [M,cl,sub_self,add_zero]
    exact (h t ht).prodMk (P.hasFDerivAt.comp_hasDerivAt t (h t ht))
  have hm (t) (ht : t∈I) : ContDiffAt ℝ 1 M (z t,z t) := by
    have a := (reg t ht).comp (f:=Prod.fst) (z t,z t) contDiffAt_fst
    have b := (reg t ht).comp (f:=Prod.snd) (z t,z t) contDiffAt_snd
    exact a.prodMk ((P.contDiff.contDiffAt.comp _ a).add
      (b.sub (P.contDiff.contDiffAt.comp _ b)))
  have same := autonomous_unique (F:=M) o c ha hb hm hu (Prod.ext rfl e.symm)
  exact fun _ ht => congrArg Prod.snd (same ht).symm

end Chords
