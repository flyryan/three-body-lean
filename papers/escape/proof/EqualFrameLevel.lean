import EqualFrameRead

/-! All three Gram measurements hold in the same field. The normal and both relations descend. -/
namespace Three.EqualFrame
noncomputable section
open RealPhase RealPhase.Data RealPhase.Data.Restriction RealPhase.Data.Trace RealPhase.Fibre Axial Ruler
variable {E : Type} [Field E] {X Y U W : V E} {D : E → E} {φ : Phase →+* E}
  {m : Data} {h : ℝ} {ℓ : V ℝ} {S : Set Snapshot} {r : Snapshot}


variable {b : Snapshot}

lemma record (w : Ruler.At m h ℓ S φ) (p : m.Persists S) (z : IsoSample.Equal S) :
    IsoEqual.Record φ := by
  have e (r : Snapshot) (i : r∈S) : IsoEqual.Record (observe (relative r)) :=
    (IsoEqual.measured (w.valid _ i)).mpr (IsoEqual.necessary w.valid (invariant_set w.valid p) z i)
  have tr (a : Edge → Phase) (u : ∀ r∈S,IsoEqual.Same (observe (relative r)) a) :
      IsoEqual.Same φ a := by
    intro b c
    rw [←sub_eq_zero,←map_sub,w.vanishes]
    rintro _ ⟨r,i,rfl⟩
    rw [map_sub,u r i b c,sub_self]
  exact ⟨tr _ fun _ j=>(e _ j).distances,tr _ fun _ j=>(e _ j).rates,tr _ fun _ j=>(e _ j).speeds⟩

def Fixed (d : V ℝ) (b : Snapshot) :=
  axisAt b=d ∧
  d ×₃ x b.1.pair=x b.1.pair+y b.1.pair+y b.1.pair ∧
  d ×₃ x b.2.pair=x b.2.pair+y b.2.pair+y b.2.pair

lemma transfer (w : Ruler.At m h ℓ S φ) (i : b∈S) {L G K : V Phase}
    (g : (φ ∘ L) ×₃ (φ ∘ G)=φ ∘ G+φ ∘ K+φ ∘ K) :
    let j:=observe (relative b)
    (j ∘ L) ×₃ (j ∘ G)=j ∘ G+j ∘ K+j ∘ K := by
  have a : φ ∘ (L ×₃ G)=φ ∘ (G+K+K) := by
    rw [map_cross,g]
    exact funext fun u=>by simp only [Pi.add_apply,Function.comp_apply,map_add]
  dsimp only
  rw [←map_cross]
  funext u
  have e : φ ((L ×₃ G) u)=φ ((G+K+K) u):=congrFun a u
  rw [←sub_eq_zero,←map_sub,w.vanishes] at e
  have f:=e _ (Set.mem_image_of_mem relative i)
  rw [map_sub,sub_eq_zero] at f
  simpa only [Pi.add_apply,Function.comp_apply,map_add] using f

end
end Three.EqualFrame
