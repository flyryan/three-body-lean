module

public import ParabolicEscape.Realize
public import Tern.Answer

@[expose] public section
noncomputable section
namespace ParabolicEscape
open Set Filter Topology Outbound
open scoped NNReal ContDiff
open Metric
variable {K a b c s t : ℝ} {x y D U A B : Chart} {F : Chart → Chart} {h:ℝ→Chart}
open scoped Matrix
open Tilt
variable {ι:Type} [Fintype ι] [DecidableEq ι] {G:ℝ} {m:ι→ℝ} {I:Set ℝ}

/-- Exactly the lists with equal masses at the two single vertices are
    realized by a turning plane and a triangular diagram of limits.
    No condition on the two masses at the repeated vertex is needed. -/
theorem criterion (e:Fin 4 ≃ ι) (g:0<G) (p:∀ l,0<m l) :
    admits e G m ↔ m (e 2)=m (e 3) := by
  refine ⟨?_,realize e g p⟩
  rintro ⟨T,q,v,w,h,d,a,s,u,y,l,n⟩
  have all (r:ι) : r=e 0 ∨ r=e 1 ∨ r=e 2 ∨ r=e 3 := by
    obtain ⟨k,rfl⟩:=e.surjective r
    fin_cases k <;> simp
  exact (Tern.moving_plane g p isOpen_Ioi isPreconnected_Ioi h d a
    (eventually_gt_atTop T) s (e.injective.ne (by decide : (0:Fin 4)≠1)) u all y l n).1

end ParabolicEscape
