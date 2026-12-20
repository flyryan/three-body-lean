import PoleJacobiReadback

/-! Clear a finite inverse-distance denominator without truncating the observation. -/
namespace Three.PoleChart.Site
noncomputable section
open Filter Topology PoleClock PoleEllipse


open RealPhase MvPolynomial

def Reduced (p : Site) (g : Phase) :=
  ∃ (d : ℕ) (f : Space → ℝ), Ready p.O f ∧
    ∀ w, p.Legal w → f w = w.1^d * observe (p.phase w) g

variable {p : Site} {f g : Phase}

lemma Reduced.add (a : p.Reduced f) (b : p.Reduced g) : p.Reduced (f+g) := by
  obtain ⟨d,F,x,e⟩ := a
  obtain ⟨c,G,y,r⟩ := b
  refine ⟨d+c,_,((Ready.par.pow c).mul x).add ((Ready.par.pow d).mul y),?_⟩
  intro w h
  rw [e w h,r w h,map_add,pow_add]
  ring

lemma Reduced.neg (a : p.Reduced f) : p.Reduced (-f) := by
  obtain ⟨d,F,x,e⟩ := a
  refine ⟨d,_,x.neg,?_⟩
  intro w h
  rw [e w h,map_neg,mul_neg]

lemma Reduced.mul (a : p.Reduced f) (b : p.Reduced g) : p.Reduced (f*g) := by
  obtain ⟨d,F,x,e⟩ := a
  obtain ⟨c,G,y,r⟩ := b
  refine ⟨d+c,_,x.mul y,?_⟩
  intro w h
  rw [e w h,r w h,map_mul,pow_add]
  ring

def small (p : Site) : Subring Phase where
  carrier := {g | p.Reduced g}
  zero_mem' := ⟨0,_,Ready.const 0,by simp⟩
  one_mem' := ⟨0,_,Ready.const 1,by simp⟩
  add_mem' := fun a b => Reduced.add a b
  mul_mem' := fun a b => Reduced.mul a b
  neg_mem' := fun a => Reduced.neg a

theorem legal_observe {w : Space} (a : p.Legal w) :
    observe (p.phase w) = atState (show Apart (p.phase w).1 from a.regular) (p.phase w).2 :=
  sample_eq _ _

end
end Three.PoleChart.Site
