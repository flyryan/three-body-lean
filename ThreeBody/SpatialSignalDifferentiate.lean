module

public import ThreeBody.SpatialSignalRates

/-! # Closure under time differentiation reduces to the generator rules -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace ThreeBody.Space.Signal

open ThreeBody.Release
open scoped RealInnerProductSpace
variable {s u : ScalarFn} {v w : VectorFn}
variable {M : Masses} {f : ℝ → Triple3} {t e : ℝ}

/-- One expression for the derivative, simultaneously at every regular point. -/
def Rate (s u : ScalarFn) : Prop :=
  ∀ ⦃M : Masses⦄ ⦃f : ℝ → Triple3⦄ ⦃e t : ℝ⦄, Physical M e f t →
    Sundman.ordinary (f t) →
      HasDerivAt (fun y => s (sample M f y)) (u (sample M f t)) t

def Closed (s : ScalarFn) : Prop := ∃ u, Poly u ∧ Rate s u

lemma Closed.parameter (h : Masses → ℝ) : Closed (fun z => h z.M) :=
  ⟨_,Poly.const 0,fun {M _ _ t} _ _ => hasDerivAt_const t (h M)⟩

lemma Closed.add (hs : Closed s) (hu : Closed u) :
    Closed (s+u) := by
  obtain ⟨p,hp,hr⟩ := hs
  obtain ⟨q,hq,ht⟩ := hu
  exact ⟨_,hp.add hq,fun {_ _ _ _} H ho => (hr H ho).add (ht H ho)⟩

lemma Closed.mul (hs : Poly s) (hu : Poly u) (hr : Closed s) (ht : Closed u) :
    Closed (s*u) := by
  obtain ⟨p,hp,hr⟩ := hr
  obtain ⟨q,hq,ht⟩ := ht
  exact ⟨_,(hp.mul hu).add (hs.mul hq),fun {_ _ _ _} H ho =>
    (hr H ho).mul (ht H ho)⟩

lemma closure (b : ∀ s ∈ generators, Closed s) (h : Poly u) : Closed u := by
  change u ∈ Algebra.adjoin ℝ generators at h
  induction h using Algebra.adjoin_induction with
  | mem y hy => exact b y hy
  | algebraMap a => exact Closed.parameter (fun _ => a)
  | add _ _ _ _ hr ht => exact hr.add ht
  | mul _ _ hs hu hr ht => exact Closed.mul hs hu hr ht

end ThreeBody.Space.Signal
