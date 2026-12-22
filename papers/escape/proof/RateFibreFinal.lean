import RateFibreChord

/-! A single impulse doing nonzero work gives a real line of different velocities at the very same placement. -/
namespace Three.RateFibre
noncomputable section
open RealPhase Filter Topology Set RealPhase.Data RealPhase.Data.Frame RealPhase.Data.Restriction PlaneGap 
variable {m : Data} {q u v : Triple} {E s t : ℝ} {ℓ n : V ℝ} {S : Set Snapshot}


theorem many (o : (q,u)∈slice m E ℓ n) {z : PairV} (b : legal q n z)
    (p : power u z≠0) : Oval.Full (slice m E ℓ n) q := by
  obtain ⟨w,a,c,d⟩:=silent o.1.1.1 o.2
  let Y (r : ℝ) := z+r • w
  have ok (r : ℝ) : legal q n (Y r) := b.sum (a.scale r)
  have bill (r : ℝ) : power u (Y r)=power u z := by
    unfold Y
    rw [sum,scale,c,mul_zero,add_zero]
  choose f g h using fun r=>next o (ok r) ((bill r).symm ▸ p)
  refine ⟨fun r=>step m u (Y r) (f r),?_,h⟩
  intro r s e
  have k : f r • Y r=f s • Y s:=compare m u e
  have j:=congrArg (power u) k
  rw [scale,scale,bill,bill] at j
  have l:=mul_right_cancel₀ p j
  rw [l] at k
  exact smul_left_injective ℝ d
    (add_left_cancel (show Y r=Y s from smul_right_injective _ (g s) k))

end
end Three.RateFibre
