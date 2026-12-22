import PhaseMinimalFinal

/-! Read scalar and vector constraints at arbitrary real zeros, without validity or rationality assumptions. -/
namespace Three.PhaseLift
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial Ruler LineShape LineLaunch IsoSample SpinAxis AxisRoom Stretch PhaseKinetic PhaseRates PhaseBarrier PhasePotential MvPolynomial
variable {m : Data} {h : ℝ} {ℓ : V ℝ} {r b : Snapshot} {S : Set Snapshot} {t : Edge}
  {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ} {j : Bool} {q u : Point} {x y : V ℝ} {P U : Triple} {e z : V ℝ} {c f a₀ b₀ : ℝ}
  {F G : Snapshot → ℝ} {D W : Snapshot → V ℝ}

def Poly (F : Snapshot→ℝ) := ∃ p : CartesianRing, ∀ r, eval (cartVars r) p=F r
def Vec (D : Snapshot→V ℝ) := ∃ p : V CartesianRing, ∀ r, eval (cartVars r) ∘ p=D r

lemma Poly.const (c : ℝ) : Poly (fun _=>c) := ⟨C c,fun _=>eval_C c⟩

lemma Poly.add (f : Poly F) (g : Poly G) : Poly (fun r=>F r+G r) := by
  obtain ⟨p,a⟩:=f
  obtain ⟨q,b⟩:=g
  exact ⟨p+q,fun r=>by rw [map_add,a,b]⟩

lemma Poly.sub (f : Poly F) (g : Poly G) : Poly (fun r=>F r-G r) := by
  obtain ⟨p,a⟩:=f
  obtain ⟨q,b⟩:=g
  exact ⟨p-q,fun r=>by rw [map_sub,a,b]⟩

lemma Poly.mul (f : Poly F) (g : Poly G) : Poly (fun r=>F r*G r) := by
  obtain ⟨p,a⟩:=f
  obtain ⟨q,b⟩:=g
  exact ⟨p*q,fun r=>by rw [map_mul,a,b]⟩

lemma Poly.sq (f : Poly F) : Poly (fun r=>F r^2) := by
  simpa only [pow_two] using f.mul f

lemma Vec.const (e : V ℝ) : Vec (fun _=>e) :=
  ⟨C ∘ e,fun _=>by funext i;simp⟩

lemma Vec.dot (d : Vec D) (w : Vec W) : Poly (fun r=>D r ⋆₃ W r) := by
  obtain ⟨p,a⟩:=d
  obtain ⟨q,b⟩:=w
  exact ⟨p ⋆₃ q,fun r=>by rw [map_dot,a,b]⟩

lemma Vec.cross (d : Vec D) (w : Vec W) : Vec (fun r=>D r ×₃ W r) := by
  obtain ⟨p,a⟩:=d
  obtain ⟨q,b⟩:=w
  exact ⟨p ×₃ q,fun r=>by rw [map_cross,a,b]⟩

lemma Poly.transfer (f : Poly F) (a : ordinaryZeros S r) (g : ∀ b∈S,F b=0) : F r=0 := by
  obtain ⟨p,h⟩:=f
  rw [←h]
  exact a p (cart_iff.mpr (fun b i=>(h b).trans (g b i)))

lemma Vec.transfer (d : Vec D) (a : ordinaryZeros S r) (g : ∀ b∈S,D b=e) : D r=e := by
  obtain ⟨p,h⟩:=d
  funext i
  have f:Poly (fun r=>D r i):=⟨p i,fun b=>congrFun (h b) i⟩
  exact sub_eq_zero.mp ((f.sub (Poly.const (e i))).transfer a
    (fun b k=>sub_eq_zero.mpr (congrFun (g b k) i)))

end
end Three.PhaseLift
