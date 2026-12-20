module

public import LinePack.Flat

@[expose] public section
noncomputable section
namespace LinePack
open LineGuard LineSeries Four Finset
open scoped Matrix Classical
open EqualStep.Pack (Site fits digits room joint upper promote fits_digits)
variable {K : Type} [Field K] [CharP K 67]

variable {h : Flat} {x e u z : K}

open Bi (A E)

omit [CharP K 67] in
lemma power_zero {q : K} {n : ℕ} (e : q^n=0) : q=0 :=
  Classical.byContradiction (fun h=>pow_ne_zero n h e)

theorem Flat.exclude (g : h.check=true) (v : K)
    (solve : ∀ x e z : K, pair h.first (x^2) z (e^2)=0 →
      pair h.second (x^2) z (e^2)=0 → x^2=v*e^2 ∧ z=(h.width:K)*e^2)
    (apart : ∀ x e : K, x^2=v*e^2 → pair h.last (x^4) (x^2*e^2) (e^4)=0 → e=0) :
    ¬Possible K 0 h.slope h.pitch True := by
  rintro ⟨x,e,u,z,c⟩
  simp only [check,Bool.and_eq_true] at g
  obtain ⟨⟨j,m⟩,b⟩:=g
  have up : Bi.plug x e 0=u := (map_zero _).trans (c.fixed trivial).symm
  have a:=c.test (by decide) (by decide) (.inl rfl) (fun _=>rfl) up
    (Bi.plug_base _ _ z) (seventh j _)
  have d:=c.test (by decide) (by decide) (.inr ⟨rfl,rfl,trivial⟩) (fun _=>rfl) up
    (Bi.plug_base _ _ z) (eighth m _)
  simp only [pair,map_add,map_mul,map_natCast,map_pow,Bi.plug_base,Bi.plug_A,Bi.plug_E] at a d
  obtain ⟨k,l⟩:=solve x e z a d
  have zp : Bi.plug x e ((h.width:Bi K)*E^2)=z := by rw [map_mul,map_natCast,map_pow,Bi.plug_E,l]
  have q:=c.test (by decide) (by decide) (.inl rfl) (fun _=>rfl) up zp (ninth b)
  simp only [pair,map_add,map_mul,map_natCast,map_pow,Bi.plug_A,Bi.plug_E] at q
  have y:=apart x e k q
  exact c.open_tuple ⟨power_zero (k.trans (by rw [y];ring)),y,c.fixed trivial,by rw [l,y];ring⟩

end LinePack
