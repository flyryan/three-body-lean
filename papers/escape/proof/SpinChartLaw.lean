import ChartedFinal

/-! The planar derivative with an arbitrary constant angular difference. -/
namespace Three.Charted
noncomputable section
open ZPlane ZPlane.Body ZPlane.UV LogPole
variable {K L : Type*} [Field K] [Field L] {ι : K →+* L}
  {a b d t x y : L} {u e v : K} {S : Subring L} {p f : UV K} {P : Body K}
variable {F : Type*} [Field F] {g : UV L →+* F} {D : UV K → UV K} {δ : F → F}
variable {B : Subring K} {w : K} {s z : L}


structure Newton (P : Body K) (B : Subring K) (w : K) (D : UV K → UV K) : Prop where
  law : Law D
  spin : w∈B
  base : ∀ a∈B, D (c a)=0
  dx : D (c P.x)=P.wedge*U
  dr : D (c P.r)=P.wedge*UV.V
  dy : D (c P.y)=c P.r*c P.speed-UV.V*(P.pairing+c w)
  dd : D (c P.d)=U*(P.pairing+c w)-c P.x*c P.speed
  du : D U= -P.wedge*c P.fx
  dv : D UV.V= -P.wedge*c P.fr

lemma newton (M : P.Model B) (k : w∈B) : ∃ D, Newton P B w D := by
  obtain ⟨D,l,j,x,r,y,v,u,t⟩ := M.motion (P.wedge*U) (P.wedge*UV.V)
    (c P.r*c P.speed-UV.V*(P.pairing+c w)) (U*(P.pairing+c w)-c P.x*c P.speed)
    (-P.wedge*c P.fx) (-P.wedge*c P.fr)
  exact ⟨D,l,k,j,x,r,y,v,u,t⟩

lemma Newton.dL (f : Newton P B w D) : D P.wedge=P.wedge*c P.torque := by
  rw [wedge,f.law.sub,prodD f.law,prodD f.law,f.dr,f.dx,f.du,f.dv,torque]
  simp only [wedge,map_mul,map_sub]
  ring

abbrev point (ι : K →+* L) (g : UV L →+* F) := (pos g).comp ι
abbrev sub (ι : K →+* L) (b : L) (g : UV L →+* F) := g.comp (subUV ι b)

lemma subpos (ι : K →+* L) (b : L) (g : UV L →+* F) (u : K) :
    sub ι b g (c u)=point ι g u := by rw [sub,RingHom.comp_apply,sub_c];rfl

lemma change (n : b≠0) (ι : K →+* L) (g : UV L →+* F) :
    pos g b*sub ι b g U=g U ∧ pos g b*sub ι b g UV.V=g UV.V := by
  simp only [sub,pos,RingHom.comp_apply,sub_u,sub_v,map_mul,←mul_assoc]
  have m : g (c b)*g (c b⁻¹)=1 := by rw [←map_mul,←map_mul,mul_inv_cancel₀ n,map_one,map_one]
  simp only [m,one_mul,and_self]

end
end Three.Charted
