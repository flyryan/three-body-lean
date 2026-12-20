module

public import LineSeries.Lift

@[expose] public section
noncomputable section
namespace LineSeries
open LineGuard Four
open scoped Matrix Classical
variable {R S : Type} {m n k : ℕ} {i j : Four.Label}

open Finset

open Polynomial
variable [CommRing R]

variable [CommRing S] {d : Seed R} {flat : Prop}

/-- Before independently varying the two scales, the top speed is X, and the
other speeds are U and V. In the flat case V includes any pitch along X. -/
structure Frame (d : Seed R) (flat : Prop) : Prop where
  valid : ValidSquare d.X d.sq
  closed : Preserves d.μ d.cube d.X d.U
  slide : flat → d.U=0
  tilt : ¬flat → d.V=(2:R) • d.U

def Seed.change (d : Seed R) (a e u z : R) : Seed R :=
  { d with a:=a,w:=z,U:=e • d.U,V:=u • d.X+e • d.V }

lemma Seed.change_map (d : Seed R) (f : R →+* S) (a e u z : R) :
    (d.change a e u z).map f=(d.map f).change (f a) (f e) (f u) (f z) := by
  simp only [Seed.change,Seed.map,Pi.smul_apply,smul_eq_mul,Pi.add_apply,map_add,map_mul]
  rfl

lemma Seed.map_id (d : Seed R) : d.map (RingHom.id R)=d := rfl
lemma Seed.map_comp {T : Type} [CommRing T] (d : Seed R) (f : R →+* S) (g : S →+* T) :
    (d.map f).map g=d.map (g.comp f) := rfl

lemma act_map (f : R →+* S) (μ : Vec R) (K : Pairs R) (Y : Vec R) (i : Label) :
    act (f ∘ μ) (fun j k=>f (K j k)) (f ∘ Y) i=f (act μ K Y i) := by
  change accel _ _ _ _-accel _ _ _ _=f (accel μ K Y i-accel μ K Y 0)
  simp only [accel,Function.comp_apply,map_sub,map_sum,map_mul]

lemma Frame.map (h : Frame d flat) (f : R →+* S) : Frame (d.map f) flat := by
  constructor
  · intro i j g
    simpa only [Seed.map,diff,map_mul,map_sub,map_pow,map_one] using
      congrArg f (h.valid i j g)
  · constructor
    · obtain ⟨r,g⟩:=h.closed.axis
      refine ⟨f r,?_⟩
      funext i
      refine (act_map f d.μ d.cube d.X i).trans ?_
      rw [g]
      exact map_mul f r (d.X i)
    · obtain ⟨r,s,g⟩:=h.closed.across
      refine ⟨f r,f s,?_⟩
      funext i
      refine (act_map f d.μ d.cube d.U i).trans ?_
      rw [g]
      simp only [Seed.map,Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add,map_mul]
  · intro v
    funext i
    simp only [Seed.map,h.slide v,Pi.zero_apply,map_zero]
  · intro v
    funext i
    simp only [Seed.map,h.tilt v,Pi.smul_apply,smul_eq_mul,map_mul,map_ofNat]

lemma Frame.order (h : Frame d flat) (a e u z : R) (g : flat → u=0) :
    Order (d.change a e u z) e d.U flat := by
  refine ⟨h.valid,h.closed,h.slide,Tube.side ..,?_⟩
  change Cover e d.X d.U flat .side (u • d.X+e • d.V)
  by_cases v : flat
  · simp only [Cover,v,true_and,ite_true,g v,zero_smul,zero_add]
    exact ⟨d.V,rfl⟩
  · simp only [Cover,v,false_and,ite_false,h.tilt v]
    exact ⟨u,2,0,by simp [mul_smul]⟩

end LineSeries
