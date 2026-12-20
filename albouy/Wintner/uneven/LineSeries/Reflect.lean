module

public import LineSeries.Expansion

@[expose] public section
noncomputable section
namespace LineSeries
open LineGuard Four
open scoped Matrix Classical
variable {R S : Type} {m n k : ℕ} {i j : Four.Label}

open Finset

variable [CommRing R] [CommRing S] {d : Seed R} {z : Seed S} {flat : Prop}

lemma reflect (f : R →+* S) (hf : Function.Injective f) (w : d.map f=z)
    (v : ValidSquare z.X z.sq)
    (u : ∃ r:R, act z.μ z.cube z.X = f r • z.X)
    (s : ∃ r t:R, act z.μ z.cube z.U = f r • z.X + f t • z.U)
    (p : flat → z.U=0) (q : ¬flat → z.V=(2:S) • z.U) : Frame d flat := by
  subst z
  refine ⟨?_,⟨?_,?_⟩,?_,?_⟩
  · intro i j h
    apply hf
    rw [map_mul,map_pow,diff,map_sub,map_one]
    exact v i j h
  · obtain ⟨r,hr⟩:=u
    refine ⟨r,?_⟩
    funext i
    apply hf
    rw [←act_map,Pi.smul_apply,smul_eq_mul,map_mul]
    exact congrFun hr i
  · obtain ⟨r,t,h⟩:=s
    refine ⟨r,t,?_⟩
    funext i
    apply hf
    rw [←act_map,Pi.add_apply,map_add]
    simp only [Pi.smul_apply,smul_eq_mul,map_mul]
    exact congrFun h i
  · intro g
    funext i
    apply hf
    rw [Pi.zero_apply,map_zero]
    exact congrFun (p g) i
  · intro g
    funext i
    apply hf
    rw [Pi.smul_apply,smul_eq_mul,map_mul,map_ofNat]
    exact congrFun (q g) i

end LineSeries
