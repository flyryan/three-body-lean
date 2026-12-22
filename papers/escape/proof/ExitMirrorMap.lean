import ExitFlatFinal

/-! Reflect a pair of relative vectors through the same plane. -/
namespace Three.ExitMirror
noncomputable section
open RealPhase Filter Topology PathForce TailKernel TailChart TailFlight TailPair ExitPlane SpanSpace ImpulseSieve 
variable {n : V ℝ} {v q b : Point} {m : Data} {g s t : ℝ} {H : Track}
  {h : Params → Track}


lemma edge_ext {x y : Point}
    (h : edgeAt x .x = edgeAt y .x) (k : edgeAt x .y = edgeAt y .y) : x=y := by
  funext i
  cases i with
  | inl i => simpa only [at_x] using congrFun h i
  | inr i => simpa only [at_y] using congrFun k i

def turn (n : V ℝ) : Point →ₗ[ℝ] Point where
  toFun x := Sum.elim (mirror n (edgeAt x .x)) (mirror n (edgeAt x .y))
  map_add' x y := by
    funext i
    cases i <;> simp only [edge_add,mirror_add,Pi.add_apply,Sum.elim_inl,Sum.elim_inr]
  map_smul' r x := by
    funext i
    cases i <;> simp only [edge_smul,mirror_smul,Pi.smul_apply,Sum.elim_inl,Sum.elim_inr,RingHom.id_apply]

lemma edge (n : V ℝ) (x : Point) (i : Edge) :
    edgeAt (turn n x) i=mirror n (edgeAt x i) := by
  have a : edgeAt (turn n x) .x=mirror n (edgeAt x .x) := by
    funext j;rw [at_x];rfl
  have b : edgeAt (turn n x) .y=mirror n (edgeAt x .y) := by
    funext j;rw [at_y];rfl
  cases i
  · exact a
  · exact b
  · rw [at_z,a,b,at_z,mirror_add]

lemma dist (n : V ℝ) (x : Point) (i : Edge) :
    RealPhase.dist (turn n x) i=RealPhase.dist x i := by
  rw [RealPhase.dist,RealPhase.dist,edge,mirror_dot]

lemma away (n : V ℝ) (a : Apart v) : Apart (turn n v) :=
  fun i=>(dist n v i).trans_ne (a i)

end
end Three.ExitMirror
