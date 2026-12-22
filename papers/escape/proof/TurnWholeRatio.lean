import TurnRootFinal

/-! Reduce a sum dominated by a single common pole. -/
namespace Three.TurnWhole
noncomputable section
open TurnField TurnRead TurnProject TurnThree TurnEnergy IsoGlobal LineField ZPlane LogPole LinePole Locus Polynomial LineValue LineChart
variable {K E : Type*} [Field K] [Field E] {P Q : Point K E}
  {S : Subring E} {h g b x y q w r : E} {u : K}


theorem vanish (v : Value P r 0) (l : h∈P.S) : Value P (h*r) 0 := by
  rw [mul_comm]
  exact Value.small.mpr ((Value.small.mp v).times l)

theorem dominant (m : x∉P.S) (n : y∈P.S) (s : w∈P.S) :
    Value P ((y+x)/(w+x)) 1 := by
  have j:x≠0:=fun u=>m (u.symm ▸ P.S.zero_mem)
  have a:Value P x⁻¹ 0:=Value.small.mpr (TurnRoot.inverse_small P.loc m)
  have b:=((vanish a n).add P.one).div ((vanish a s).add P.one) (by simp)
  rw [zero_add,div_one,show y*x⁻¹+1=(y+x)*x⁻¹ by rw [add_mul,mul_inv_cancel₀ j],
    show w*x⁻¹+1=(w+x)*x⁻¹ by rw [add_mul,mul_inv_cancel₀ j],
    mul_div_mul_right _ _ (inv_ne_zero j)] at b
  exact b

theorem small (n : b≠0) (s : b⁻¹∈P.S) (l : Value P y 0) (m : Value P w 0) :
    Value P (y/(w+b)) 0 := by
  have i:=vanish l s
  have j:=vanish m s
  rw [mul_comm] at i j
  have a:=i.div (j.add P.one) (by simp)
  rwa [zero_div,show w*b⁻¹+1=(w+b)*b⁻¹ by rw [add_mul,mul_inv_cancel₀ n],
    mul_div_mul_right _ _ (inv_ne_zero n)] at a

end
end Three.TurnWhole
