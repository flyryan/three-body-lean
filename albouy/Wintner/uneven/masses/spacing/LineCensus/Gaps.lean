module

public import LineCensus.Dichotomy

@[expose] public section
noncomputable section
namespace LineCensus
open Four Tilt Horizon Compass Set Filter Topology
open scoped Matrix Classical

open Beam
variable {m X : Four.Label→ℝ} {G a b c d e f : ℝ}

def Allows (G : ℝ) (m : Four.Label→ℝ) (a b c : ℝ) : Prop :=
  ∃ I q v u x, Separate (fun i=>G*m i) I q v u ∧
    (∀ᶠ t in atTop, Flat (q t)) ∧ ¬Plane I q ∧
    Line x u ∧ x ⬝ᵥ x=1 ∧ StrictMono (angle u x) ∧
    angle u x 1-angle u x 0=a ∧ angle u x 2-angle u x 1=b ∧ angle u x 3-angle u x 2=c

def OptionAt (m : Four.Label→ℝ) (a b c : ℝ) : Prop := ∃ G,0<G ∧ Allows G m a b c

theorem OptionAt.split (p : ∀ i,0<m i) (k : OptionAt m a b c) :
    (PairedOrder m ∧ a=c) ∨ (¬PairedOrder m ∧ ∃ X κ, StrictMono X ∧ Steady m X κ ∧
       X 1-X 0=a ∧ X 2-X 1=b ∧ X 3-X 2=c) := by
  obtain ⟨_,g,_,_,_,_,_,r,t,w,l,h,s,ha,hb,hc⟩:=k
  rcases alternative g p r t w l h s with ⟨u,z⟩|⟨u,κ,z⟩
  · exact .inl ⟨u,(ha.symm.trans (z 2 3)).trans hc⟩
  exact .inr ⟨u,_,_,s,remove_gravity g z,ha,hb,hc⟩

theorem OptionAt.proportional (p : ∀ i,0<m i) (w : ¬PairedOrder m)
    (k : OptionAt m a b c) (r : OptionAt m d e f) :
    ∃ t : ℝ,0<t ∧ a=t*d ∧ b=t*e ∧ c=t*f := by
  obtain ⟨_,X,κ,x,u,r₁,r₂,r₃⟩:=(k.split p).resolve_left (fun h=>w h.1)
  obtain ⟨_,Y,μ,y,v,s₁,s₂,s₃⟩:=(r.split p).resolve_left (fun h=>w h.1)
  have h : Chamber X Y:=fun i j=>x.lt_iff_lt.trans y.lt_iff_lt.symm
  obtain ⟨t,z,ht,hz⟩:=unique_line p x.injective y.injective h u v
  refine ⟨t,ht,?_⟩
  rw [←r₁,←r₂,←r₃,←s₁,←s₂,←s₃,hz 0,hz 1,hz 2,hz 3]
  constructor
  · ring
  constructor <;> ring

lemma OptionAt.positive (k : OptionAt m a b c) : 0<a ∧ 0<b ∧ 0<c := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,s,rfl,rfl,rfl⟩:=k
  exact ⟨sub_pos.mpr (s (by decide)),sub_pos.mpr (s (by decide)),sub_pos.mpr (s (by decide))⟩

theorem last_gap (p : ∀ i,0<m i) (k : OptionAt m a b c) (r : OptionAt m a b f) : c=f := by
  by_cases w : PairedOrder m
  · exact ((Or.resolve_right (k.split p) (fun h=>h.1 w)).2.symm.trans
      (Or.resolve_right (r.split p) (fun h=>h.1 w)).2)
  obtain ⟨t,_,l,_,n⟩:=k.proportional p w r
  have o : t=1:=mul_right_cancel₀ k.positive.1.ne' (l.symm.trans (one_mul a).symm)
  simpa [o] using n

end LineCensus
