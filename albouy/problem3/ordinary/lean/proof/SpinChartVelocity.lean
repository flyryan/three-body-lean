import SpinChartDrift

/-! Newtonian accelerations after changing the velocity coordinates. -/
namespace Three.Charted
noncomputable section
open ZPlane ZPlane.Body ZPlane.UV LogPole
variable {K L : Type*} [Field K] [Field L] {ι : K →+* L}
  {a b d t x y : L} {u e v : K} {S : Subring L} {p : UV K} {P : Body K}
variable {F : Type*} [Field F] {g : UV L →+* F} {D : UV K → UV K} {δ : F → F}
variable {B : Subring K} {w : K} {s z : L}
variable (h : Lift ι b d g D δ) (f : Newton P B w D)
include h f


lemma acc_u (n : b≠0) (m : d=s*a)
    {y : F} (k : δ (pos g b)=pos g b*y) :
    δ (g U)=y*g U-crossW P s ι g*pos g (a*ι P.fx) := by
  rw [←cross_eq P _ n,←(change n ι g).1,prodD h.law,k,
    h.along,f.du,map_mul,map_neg,subpos,m,map_mul,map_mul]
  change _ = _ - _ * (_ * point ι g P.fx)
  ring

lemma acc_v (n : b≠0) (m : d=s*a)
    {y : F} (k : δ (pos g b)=pos g b*y) :
    δ (g UV.V)=y*g UV.V-crossW P s ι g*pos g (a*ι P.fr) := by
  rw [←cross_eq P _ n,←(change n ι g).2,prodD h.law,k,
    h.along,f.dv,map_mul,map_neg,subpos,m,map_mul,map_mul]
  change _ = _ - _ * (_ * point ι g P.fr)
  ring

end
end Three.Charted
