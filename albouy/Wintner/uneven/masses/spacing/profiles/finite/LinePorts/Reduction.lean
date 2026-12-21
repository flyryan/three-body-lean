module

public import LinePorts.Scale

@[expose] public section
namespace LinePorts
noncomputable section
open scoped Matrix Classical
open Four Beam LineGuard LineRadial
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "cf" => (PowerSeries.coeff (R:=ℝ))


open EqualStep LinePairs
variable {F : Frame} {m : Col} {u v l a δ t p g : ℝ}

def scalesOf (a l g : ℝ) := (((a*l)⁻¹)^2,((a*l)⁻¹*g)^2)

theorem reduction (e : F.X=sites u v)
    (o : F.Y=p • F.X+shape δ t) (b : l≠0)
    (f : Family m u v l a 0 δ t p g) :
    ∃ J P L N,Record F (l⁻¹ • m) (scalesOf a l g).1 (scalesOf a l g).2 J P L N := by
  have n:=inv_ne_zero (mul_ne_zero f.scale b)
  obtain ⟨J,P,L,N,h⟩:=f.data _ n
  have x : (a*l)⁻¹*a=l⁻¹ := by
    rw [mul_inv_rev, mul_assoc,inv_mul_cancel₀ f.scale,mul_one]
  rw [x] at h
  exact ⟨_,_,_,_,normalized e o n b h⟩

theorem width_list (e : F.X=sites u v)
    (o : F.Y=p • F.X+shape δ t) (b : l≠0)
    (h : Chart F (l⁻¹ • m)) (s : Admissible (F.params (l⁻¹ • m))) :
    ∃ b : Finset (ℝ × ℝ),b.card ≤ 18 ∧
    ∀ a g,Family m u v l a 0 δ t p g → scalesOf a l g ∈ b := by
  obtain ⟨S,j,z⟩:=list F _ h s
  refine ⟨S,j,fun a g f=>?_⟩
  obtain ⟨J,P,L,N,c⟩:=reduction e o b f
  exact z _ _ (pow_ne_zero _ (inv_ne_zero (mul_ne_zero f.scale b))) J P L N c

#print axioms reduction
#print axioms width_list

end

end LinePorts
