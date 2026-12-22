import IsoPencilData

/-! The construction fixes the positions at any prescribed positive, zero, or negative energy. -/
namespace Three.IsoPencil
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Axial LineLaunch IsoSample IsoDegrees
variable {m : Data} {h t u : ℝ} {r b : Snapshot} {I : Set ℝ} {p v : ℝ → Triple} {s : ℝ}


lemma lengths (m : Data) (h : ℝ) :
    len ((start m h).b-(start m h).a)=2*span m h ∧
    len ((start m h).c-(start m h).b)=span m h ∧
    len ((start m h).c-(start m h).a)=span m h := by
  have d:=deep m h
  refine ⟨?_,?_,?_⟩ <;> unfold len <;>
    apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)).mpr <;>
    norm_num [dot3,start]
  ring

lemma first (a : m.m₁=m.m₂) (h t : ℝ) :
    m.kinetic (speed m h t)=|h|+1 := by
  refine Eq.trans ?_ (square m h t)
  norm_num [Data.kinetic,speed,dot3,denom,←a]
  ring

lemma second (a : m.m₁=m.m₂) (h : ℝ) :
    m.potential (start m h)=|h|+1-h := by
  obtain ⟨b,c,d⟩:=lengths m h
  unfold Data.potential
  rw [b,c,d,←a]
  calc
    _=attraction m/span m h:=by
      have g:=deep m h
      unfold attraction
      field_simp
      ring
    _=_:=by rw [span,div_div_cancel₀ (high m).2.ne']

lemma shell (a : m.m₁=m.m₂) (h t : ℝ) :
    launch m h t∈m.shell h 0 := by
  refine ⟨valid a h t,?_,spin a h t⟩
  change m.kinetic (speed m h t)-m.potential (start m h)=h
  rw [first a,second a]
  ring

end
end Three.IsoPencil
