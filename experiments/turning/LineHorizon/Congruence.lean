module

public import LineHorizon.Finite

@[expose] public section
namespace LineHorizon
noncomputable section
open scoped Matrix Classical
open Four Tilt Horizon Beam LineGuard LineCurve RealPatch Set Filter MvPolynomial

open LineMirror
variable {d : ℕ} {x : ℝ}

lemma lower (k : d ∣ 2077) (a : Lift 2077 x 1) : Lift d x 1 := by
  obtain ⟨u,v,n,h,e,s⟩:=a
  let f : ZMod 2077 →+* ZMod d:=ZMod.castHom k _
  exact ⟨u,v,n,h,by simpa only [map_intCast,map_one] using congrArg f e,
    by simpa only [map_intCast,map_one] using congrArg f s⟩

lemma anchor (a : Lift d x 1) (p : Eqn) (k : residues d p≠0) :
    Polynomial.aeval x (ratio p)≠0 := by
  have b : Lift d 2 2:=by simpa using Lift.int d 2
  have c : Lift d 4 4:=by simpa using Lift.int d 4
  rw [evaluate]
  refine ((b.add a).pass (c.add (b.mul a)) p).nz ?_
  have e : ![2+(1:ZMod d),4+2*1]=fun i=>(LineCurve.center i : ZMod d) := by
    funext i
    fin_cases i <;> norm_num [LineCurve.center]
  rw [e]
  exact k

theorem residue (a : Lift 2077 x 1) : Decides x := by
  obtain ⟨p,s,h⟩:=LineHorizon.barrier
  apply valid (classifies h)
  obtain ⟨q,r,rfl,k,v⟩:=s
  rw [map_mul,map_mul]
  exact mul_ne_zero (anchor (lower (by decide : 31∣2077) a) q k)
    (anchor (lower (by decide : 67∣2077) a) r v)

/-- Before specifying the masses or the scale one may prescribe the
ratio from this explicit dense family of rationals. -/
theorem rational :
    Dense (sitesIn 2077 1) ∧ ∀ x∈sitesIn 2077 1,(∃ t : ℚ,(t:ℝ)=x) ∧ Decides x :=
  ⟨LineMirror.dense 1 (by decide),fun _ a=>⟨Lift.rational a,residue a⟩⟩

theorem arithmetic (i j : ℕ) :
    Decides ((1+2077*(i:ℝ))/(1+2077*(j:ℝ))) := by
  apply residue
  refine ⟨1+2077*(i:ℤ),1+2077*(j:ℤ),?_,?_,?_,?_⟩
  · push_cast;positivity
  · push_cast;exact div_mul_cancel₀ _ (by positivity)
  · push_cast;rw [show (2077:ZMod 2077)=0 by decide,zero_mul,add_zero]
  · push_cast;rw [show (2077:ZMod 2077)=0 by decide,zero_mul,add_zero]

end

end LineHorizon
