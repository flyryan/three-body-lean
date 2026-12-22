import SpinChartLaw

/-! The scaled determinant and angular pairing have regular polynomial expressions. -/
namespace Three.Charted
noncomputable section
open ZPlane ZPlane.Body ZPlane.UV LogPole
variable {K L : Type*} [Field K] [Field L] {ι : K →+* L}
  {a b d t x y : L} {u e v : K} {S : Subring L} {p f : UV K} {P : Body K}
variable {F : Type*} [Field F] {g : UV L →+* F} {D : UV K → UV K} {δ : F → F}
variable {B : Subring K} {w : K} {s z : L}


def crossW (P : Body K) (s : L) (ι : K →+* L) (g : UV L →+* F) :=
  pos g s*point ι g P.r*g U-pos g s*point ι g P.x*g UV.V

def dotW (P : Body K) (w : K) (s b : L) (ι : K →+* L) (g : UV L →+* F) :=
  pos g s*point ι g P.y*g U+pos g s*point ι g P.d*g UV.V+
    pos g s*pos g b*point ι g w

lemma cross_eq (P : Body K) (s : L) (n : b≠0) (ι : K →+* L) (g : UV L →+* F) :
    pos g s*pos g b*sub ι b g P.wedge=crossW P s ι g := by
  rw [wedge,map_sub,map_mul,map_mul,subpos,subpos,crossW]
  have k := change n ι g
  linear_combination pos g s * point ι g P.r*k.1 - pos g s * point ι g P.x*k.2

lemma dot_eq (P : Body K) (w : K) (s : L) (n : b≠0) (ι : K →+* L) (g : UV L →+* F) :
    pos g s*pos g b*sub ι b g (P.pairing+c w)=dotW P w s b ι g := by
  rw [map_add,pairing,map_add,map_mul,map_mul,subpos,subpos,subpos,dotW]
  have k := change n ι g
  linear_combination pos g s * point ι g P.y*k.1 + pos g s * point ι g P.d*k.2

lemma Lift.along (h : Lift ι b d g D δ) (p : UV K) :
    δ (sub ι b g p)=pos g d*sub ι b g (D p) := h.chain p

lemma Lift.velocity (h : Lift ι b d g D δ) (x : K) :
    δ (point ι g x)=pos g d*sub ι b g (D (c x)) := by
  rw [←subpos ι b,h.along]

lemma constant (h : Lift ι b d g D δ) (f : Newton P B w D)
    {a : K} (m : a∈B) : δ (point ι g a)=0 := by
  rw [h.velocity,f.base a m,map_zero,mul_zero]

end
end Three.Charted
