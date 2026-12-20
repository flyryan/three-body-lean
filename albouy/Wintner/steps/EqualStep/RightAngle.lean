module

public import EqualStep.Hinge
public import EqualStep.InclinedEnd

@[expose] public section
namespace EqualStep.Pack
open Finset

open Four
local notation "ps" => PowerSeries ℝ
variable {s : Site} {X : List ℝ} {d : Data}
  {r a β δ t p w : ℝ} {P L N : Label→ps} {J : Label→Label→ps}

theorem orthogonal (x : Signature r) (h : 0<r) (e : r≠1) :
    ∃ a t p w J P L N, a≠0 ∧ 0<w ∧ Script r a 0 1 t p w J P L N ∧
    cutP t r≠0 ∧ 84*p*cutP t r= -cutJ t r := by
  obtain ⟨a,β,t,p,w,J,P,L,N,k,z,u,⟨g,i⟩|⟨v,q⟩⟩:=alternatives x h e
  · subst β
    exact ⟨a,t,p,w,J,P,L,N,k,z,u,i⟩
  exact (Inclined.no_half_shear k h (fun f=>e f.1) q u v).elim

end EqualStep.Pack
