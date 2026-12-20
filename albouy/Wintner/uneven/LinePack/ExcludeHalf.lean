module

public import LinePack.Half

@[expose] public section
noncomputable section
namespace LinePack
open LineGuard LineSeries Four Finset
open scoped Matrix Classical
open EqualStep.Pack (Site fits digits room joint upper promote fits_digits)
variable {K : Type} [Field K] [CharP K 67]

variable {h : Half} {x e u z : K}

lemma map_linear {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (l : Lin) (x e : R) :
    f (linear l x e)=linear l (f x) (f e) := by simp only [linear,map_add,map_mul,map_natCast]

lemma map_quadratic {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (l : Quad) (x e : R) :
    f (quadratic l x e)=quadratic l (f x) (f e) := by
  simp only [quadratic,map_add,map_mul,map_pow,map_natCast]

open Bi (A E)

theorem Half.exclude (g : h.check=true)
    (pitch : ∀ x e u : K, (h.pivot:K)*u+linear h.line x e=0 → u=linear h.pitch x e)
    (width : ∀ x e z : K, (h.pivot':K)*z+quadratic h.row x e=0 → z=quadratic h.width x e)
    (apart : ∀ x e : K, cubic h.last x e=0 → fourth h.extra x e=0 → x=0 ∧ e=0) :
    ¬Possible K 34 h.slope 0 False := by
  rintro ⟨x,e,u,z,c⟩
  simp only [check,Bool.and_eq_true] at g
  obtain ⟨⟨⟨s,t⟩,a⟩,b⟩:=g
  have hu : u=linear h.pitch x e := by
    have j:=c.test (by decide) (by decide) (.inl rfl) (fun h=>h.elim)
      (Bi.plug_base _ _ u) (Bi.plug_base _ _ z) (sixth s _ _)
    apply pitch
    simpa only [map_mul,map_add,map_natCast,map_linear,Bi.plug_base,Bi.plug_A,Bi.plug_E] using j
  have up : Bi.plug x e (linear h.pitch A E)=u := by rw [map_linear,Bi.plug_A,Bi.plug_E,hu]
  have hz : z=quadratic h.width x e := by
    have j:=c.test (by decide) (by decide) (.inl rfl) (fun h=>h.elim) up
      (Bi.plug_base _ _ z) (seventh t _)
    apply width
    simpa only [map_mul,map_add,map_natCast,map_quadratic,Bi.plug_base,Bi.plug_A,Bi.plug_E] using j
  have zp : Bi.plug x e (quadratic h.width A E)=z := by
    rw [map_quadratic,Bi.plug_A,Bi.plug_E,hz]
  have r:=c.test (by decide) (by decide) (.inl rfl) (fun h=>h.elim) up zp (eighth a)
  have v:=c.test (by decide) (by decide) (.inl rfl) (fun h=>h.elim) up zp (ninth b)
  simp only [cubic,fourth,map_add,map_mul,map_pow,map_natCast,Bi.plug_A,Bi.plug_E] at r v
  obtain ⟨i,j⟩:=apart x e r v
  exact c.open_tuple ⟨i,j,by simp [hu,i,j,linear],by simp [hz,i,j,quadratic]⟩

end LinePack
