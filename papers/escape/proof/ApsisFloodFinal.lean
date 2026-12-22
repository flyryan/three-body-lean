import ApsisFloodSteps

/-! One hyperbolic reading suffices for the whole frame, with no upper energy bound. -/
namespace Three.ApsisFlood
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace Ruler ApsisEnergy Filter Topology ApsisSheet ApsisView ApsisPort ApsisImage PhasePath
variable {m : Data} {t h k R a d u : ℝ} {I : Set ℝ} {p v : ℝ→Triple} {s : ℝ}
  {ℓ H A B X Y U W N L : V ℝ} {r b : Snapshot} {S T : Set Snapshot} {E : Set (V ℝ)}


theorem every (f : ApsisView.Frame m k H a B S) (i : T⊆S)
    (p : LineComplete.polynomial m T) (g : m.Persists T)
    (d : A∈readings k H T) (w : k^2<A ⋆₃ A) (y : H ⋆₃ Y=0) :
    Y∈readings k H T := by
  let D:=Y-A
  have o : H ⋆₃ D=0:=by rw [show D=Y-A by rfl,dot_sub,y,perpendicular f i d,sub_zero]
  have h : triple (fun s=>A+s • D):=(ApsisPort.const A).add ((ApsisPort.const D).scale .id)
  suffices (fun s=>A+s • D) (1:ℝ)∈readings k H T by simpa [D] using this
  apply (ApsisImage.algebraic f i p g).extrapolate h
  let z:=fun s:ℝ=>(s/(4*k)) • D
  have b : 4*k≠0:=mul_ne_zero (by norm_num) f.attractive.ne'
  have q : triple z:=(ApsisPort.const D).scale (Regular.id.div (.const _) b b)
  have small : z 0 ⋆₃ z 0<1:=by simp [z]
  filter_upwards [(q.dot q).cont.eventually (gt_mem_nhds small)] with s hs
  have e : H ⋆₃ z s=0:=by unfold z;rw [dot_mul,o,mul_zero]
  obtain ⟨N,L,u,v,c⟩:=steps f.moving e (le_of_lt hs)
  have j:=rings f i p g d w u v
  rw [add_assoc,←smul_add,c,smul_smul] at j
  unfold z at j
  rw [smul_smul,show 2*k*2*(s/(4*k))=s by have hb : k≠0:=f.attractive.ne';field_simp;ring] at j
  exact j

theorem whole (f : ApsisView.Frame m k H a B S) (i : T⊆S)
    (p : LineComplete.polynomial m T) (g : m.Persists T)
    (d : A∈readings k H T) (w : k^2<A ⋆₃ A) : T=S := by
  refine Set.Subset.antisymm i fun r j=>?_
  exact (ApsisView.criterion f i p.sliced).mp g r j
    (every f i p g d w (recover f j).2.1)

end
end Three.ApsisFlood
