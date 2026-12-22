import SpinChartTerms

/-! All four changes of position after independent changes of scale in position and velocity. -/
namespace Three.Charted
noncomputable section
open ZPlane ZPlane.Body ZPlane.UV LogPole
variable {K L : Type*} [Field K] [Field L] {ι : K →+* L}
  {a b d t x y : L} {u e v : K} {S : Subring L} {p : UV K} {P : Body K}
variable {F : Type*} [Field F] {g : UV L →+* F} {D : UV K → UV K} {δ : F → F}
variable {B : Subring K} {w : K} {s z : L}
variable (h : Lift ι b d g D δ) (f : Newton P B w D)
include h f


lemma drift_x (s : L) (n : b≠0) (m : d=z*b^2) :
    pos g s*δ (point ι g P.x)=pos g z*(crossW P s ι g*g U) := by
  rw [h.velocity,f.dx,map_mul,←cross_eq P _ n,←(change n ι g).1,m,map_mul,map_pow]
  ring

lemma drift_r (s : L) (n : b≠0) (m : d=z*b^2) :
    pos g s*δ (point ι g P.r)=pos g z*(crossW P s ι g*g UV.V) := by
  rw [h.velocity,f.dr,map_mul,←cross_eq P _ n,←(change n ι g).2,m,map_mul,map_pow]
  ring

lemma drift_y (s : L) (n : b≠0) (m : d=z*b^2) :
    pos g s*δ (point ι g P.y)=pos g z*
      (pos g s*point ι g P.r*pos g (b^2*ι P.speed)-g UV.V*dotW P w s b ι g) := by
  rw [h.velocity,f.dy,map_sub,map_mul,map_mul,subpos,subpos,
    ←dot_eq P w _ n,←(change n ι g).2,m,map_mul,map_pow,map_mul,map_pow]
  change _ = _ * (_ * (_ * point ι g P.speed) - _)
  ring

lemma drift_d (s : L) (n : b≠0) (m : d=z*b^2) :
    pos g s*δ (point ι g P.d)=pos g z*
      (g U*dotW P w s b ι g-pos g s*point ι g P.x*pos g (b^2*ι P.speed)) := by
  rw [h.velocity,f.dd,map_sub,map_mul,map_mul,subpos,subpos,
    ←dot_eq P w _ n,←(change n ι g).1,m,map_mul,map_pow,map_mul,map_pow]
  change _ = _ * (_ - _ * (_ * point ι g P.speed))
  ring

end
end Three.Charted
