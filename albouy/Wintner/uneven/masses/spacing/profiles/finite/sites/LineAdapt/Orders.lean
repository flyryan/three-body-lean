module

public import LineAdapt.Sample

@[expose] public section
namespace LineAdapt
noncomputable section
open scoped Matrix Classical
open LineJet LineRibbon LineRecast LineFold


open LineBasis (Axes)
open LineGuard

namespace Site

def From (S : Site) (a d p g : ℝ) :=
  Family S.m S.G.u S.G.v S.l a 0 (d*S.box.d) (d*S.box.t) p g

def Center (S : Site) := Balanced S.m S.G.u S.G.v S.l

variable {S : Site} {a d p g : ℝ}

lemma moments (M : Axes) :
    M.sample 1 0 .third=1/(2*M.det)*bend M.X M.T M.M ∧
    M.sample 2 0 .third=1/(2*M.det)*(8*knot M.X M.T (pair M.mass M.X)) := by
  rw [M.sample1,moment_sq,M.cofactor,M.cofactor,LineGuard.knot,mul_div_cancel₀ _ (by norm_num : (8:ℝ)≠0)]
  exact ⟨rfl,rfl⟩

theorem fifth (h : S.Center) (f : S.From a d p g) (u : d≠0) :
    2*p*S.raw.P+d*S.raw.K=0 := by
  let M:=S.plane d 1 u one_ne_zero
  have w := (Family.low f h).2.1
  change (1-4*(0:ℝ)^2)*knot M.X M.T (pair M.mass M.X)+p*bend M.X M.T M.M/4=0 at w
  obtain ⟨b,c⟩:=moments M
  rw [show M.det=d by rw [det,mul_one],S.read u one_ne_zero] at b c
  simp only [pow_zero,pow_one,mul_one,Pi.smul_apply,smul_eq_mul,triple,div_one] at b c
  field_simp at b c
  apply mul_left_cancel₀ (pow_ne_zero 2 u)
  rw [mul_zero]
  unfold Start.P Start.K
  linear_combination 4*w + p*b + c/2

end Site

end

end LineAdapt
