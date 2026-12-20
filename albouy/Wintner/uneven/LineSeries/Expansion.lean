module

public import LineSeries.Frame

@[expose] public section
noncomputable section
namespace LineSeries
open LineGuard Four
open scoped Matrix Classical
variable {R S : Type} {m n k : ℕ} {i j : Four.Label}

open Finset

open Polynomial
variable [CommRing R]

variable [CommRing S] {d : Seed R} {flat : Prop} {a e u z : R}

def Seed.expand (d : Seed R) (U Z : Bi R) : Seed (Bi R) :=
  (d.map Bi.base).change Bi.A Bi.E U Z

lemma Seed.specialize (d : Seed R) (a e : R) (U Z : Bi R) :
    (d.expand U Z).map (Bi.plug a e)=d.change a e (Bi.plug a e U) (Bi.plug a e Z) := by
  rw [expand,change_map,Bi.plug_A,Bi.plug_E,map_comp]
  have h : (Bi.plug a e).comp Bi.base=RingHom.id R :=
    RingHom.ext (fun r=>Bi.plug_base a e r)
  rw [h,map_id]

lemma Seed.lower (d : Seed R) (f : R →+* S) (U Z : Bi R) :
    (d.expand U Z).map (Bi.reduce f)=(d.map f).expand (Bi.reduce f U) (Bi.reduce f Z) := by
  rw [expand,change_map,Bi.red_A,Bi.red_E,map_comp,expand,map_comp]
  have h : (Bi.reduce f).comp Bi.base=Bi.base.comp f :=
    RingHom.ext (Bi.red_base f)
  rw [h]

lemma Frame.factors [IsDomain R] (h : Frame d flat)
    (U Z : Bi R) (g : flat → U=0) (hn : 4≤n)
    (index : k=1 ∨ (k=2 ∧ n%2=0 ∧ flat)) :
    Bi.E^3 * Bi.A^k ∣ output (d.expand U Z) n := by
  have u := h.map (Bi.base (R:=R))
  apply LineSeries.factors (u.order _ _ _ Z g) rfl hn
  rcases index with q|⟨p,q,t⟩
  · exact Or.inl q
  · refine Or.inr ⟨p,q,?_⟩
    exact (congrArg (Bi.E • ·) (u.slide t)).trans (smul_zero _)

lemma Bi.lift_flat (f : R →+* S) (hf : Function.Surjective f) {Y : Bi S}
    (t : flat → u=0) (r : flat → Y=0) (h : plug (f a) (f e) Y=f u) :
    ∃ P : Bi R, plug a e P=u ∧ reduce f P=Y ∧ (flat → P=0) := by
  by_cases v : flat
  · exact ⟨0,(map_zero _).trans (t v).symm,(map_zero _).trans (r v).symm,fun _=>rfl⟩
  · obtain ⟨P,g,c⟩:=lifts f hf a e u h
    exact ⟨P,g,c,fun h=>(v h).elim⟩

/-- The two scales can reduce to zero, independently of the real nonvanishing
conditions. A modular equation only has to hold at the smaller substitutions
for the pitch and transverse scale already forced by earlier equations. -/
theorem Frame.test [IsDomain R] [IsDomain S] (h : Frame d flat)
    (f : R →+* S) (hf : Function.Surjective f)
    (ha : a≠0) (he : e≠0) (t : flat → u=0) (hn : 4≤n)
    (index : k=1 ∨ (k=2 ∧ n%2=0 ∧ flat))
    (phys : output (d.change a e u z) n=0)
    {U Z W : Bi S} (r : flat → U=0)
    (hu : Bi.plug (f a) (f e) U=f u) (hz : Bi.plug (f a) (f e) Z=f z)
    (row : output ((d.map f).expand U Z) n=Bi.E^3 * Bi.A^k * W) :
    Bi.plug (f a) (f e) W=0 := by
  obtain ⟨P,p,q,g⟩:=Bi.lift_flat f hf t r hu
  obtain ⟨Q,b,c⟩:=Bi.lifts f hf a e z hz
  apply Bi.vanish f ha he (h.factors P Q g hn index)
  · rw [map_output,Seed.specialize,p,b,phys]
  · rw [map_output,Seed.lower,q,c,row]

end LineSeries
