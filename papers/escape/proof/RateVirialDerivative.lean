import RateVirialSigns

/-! The virial identity on an arbitrary ordinary interval in Cartesian coordinates. -/
namespace Three.RateVirial
noncomputable section
open RealPhase Filter Topology Set RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap ScaleRay RateRigid
variable {m : Data} {q u v : Triple} {E s t : ℝ} {ℓ n : V ℝ} {S : Set Snapshot} {I : Set ℝ} {p w : ℝ → Triple} {b : Point}


lemma dot_deriv {f g : ℝ → V ℝ} {x y : V ℝ}
    (a : ∀ i,HasDerivAt (fun t=>f t i) (x i) s)
    (d : ∀ i,HasDerivAt (fun t=>g t i) (y i) s) :
    HasDerivAt (fun t=>f t ⋆₃ g t) (x ⋆₃ g s+f s ⋆₃ y) s := by
  have v (i : Fin 3):=(a i).mul (d i)
  convert! ((v 0).add (v 1)).add (v 2) using 1
  simp only [dot3]
  ring

lemma virial (c : m.CartesianMotion I p w) (i : s∈I)
    (f : m.energy (p s) (w s)=E) :
    HasDerivAt (fun t=>moment m (p t) (w t)) (2*E+m.potential (p s)) s := by
  have a:=c.first s i
  have d:=c.second s i
  have A:= (dot_deriv (f:=fun t=>(p t).a) (g:=fun t=>(w t).a) a.a d.a).const_mul m.m₁
  have B:= (dot_deriv (f:=fun t=>(p t).b) (g:=fun t=>(w t).b) a.b d.b).const_mul m.m₂
  have C:= (dot_deriv (f:=fun t=>(p t).c) (g:=fun t=>(w t).c) a.c d.c).const_mul m.m₃
  convert! (A.add B).add C using 1
  have r:=force m (c.apart s i)
  rw [←f,energy,kinetic]
  unfold moment at r
  linear_combination -r

end
end Three.RateVirial
