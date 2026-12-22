import SingleLevel

/-! Freeing one component of a nonzero angular vector by infinitesimal
rotation. All calculations take place before any quotient by rotations. -/
namespace Three.RealPhase.Data
noncomputable section
open Symmetry

variable {m : Data} {P J : Ideal Phase} {D : Phase → Phase} {i j : Fin 3}

structure Turns (D : Phase → Phase) (i j : Fin 3) (x : V Phase) : Prop where
  first : D (x i)=x j
  second : D (x j)= -x i
  rest (k) : k≠i → k≠j → D (x k)=0

def axis (i j : Fin 3) : V ℝ := unit j ×₃ unit i
lemma turns_of_move (h : i≠j) {x} (v : Moves D 0 (sc ∘ axis i j) x) : Turns D i j x := by
  have e (a : Fin 3) : sc ∘ unit a=unit a := by
    funext b
    simp [unit,apply_ite sc]
  rw [Moves,turn,zero_smul,zero_add,axis,map_cross,e,e,cross_double,dot_unit,dot_unit] at v
  have z (k) : D (x k)=x j*(unit i k)-x i*(unit j k) := congrFun v k
  exact ⟨by simp [z,unit,h.symm],by simp [z,unit,h],
    fun k a b => by simp [z,unit,a.symm,b.symm]⟩

structure Rotation (m : Data) (i j : Fin 3) (D : Phase → Phase) : Prop where
  change : m.Change D
  const (r) : D (sc r)=0
  energy : D m.H=0
  square : D m.S=0
  angular : Turns D i j m.L
  pos (e) : Turns D i j (edgeP e)
  vel (e) : Turns D i j (edgeV e)

lemma rotate (m : Data) (h : i≠j) : ∃ D, m.Rotation i j D := by
  obtain ⟨D,k⟩ := Transformation.exists_action (m.pure (s:=0) (t:=0) (by norm_num)) (axis i j)
  refine ⟨D,k.change,fun r => (k.action.real r).trans (map_zero _),?_,?_,?_,?_,?_⟩
  · rw [k.H];simp
  · rw [k.S];simp
  · apply turns_of_move h
    simpa only [zero_add,map_zero] using k.L
  · intro e; apply turns_of_move h
    simpa only [map_zero] using k.action.moves_q e
  · intro e; apply turns_of_move h
    simpa only [map_zero] using k.action.moves_v e

lemma plane_norm (d : Law D) {x : V Phase} (t : Turns D i j x) :
    D (x i*x i+x j*x j)=0 := by
  rw [d.add,prodD d,prodD d,t.first,t.second]
  ring

section Fields
variable {E : Type} [Field E]

lemma recover_pair {a b u v : E} (n : a*a+b*b≠0) (x : a*u+b*v=0) (y : a*v-b*u=0) :
    u=0 ∧ v=0 := by
  constructor
  · apply mul_left_cancel₀ n
    linear_combination a*x-b*y
  · apply mul_left_cancel₀ n
    linear_combination b*x+a*y

lemma Turns.freeze (d : Law D) {x y : V Phase} (t : Turns D i j x) (s : Turns D i j y)
    (z : Test D J E) (n : x i*x i+x j*x j∉J) (a : z.z (x i)=0) (b : z.z (x j)=0) :
    ∀ k, z.z (y k)=0 := by
  have h := z.fixed (x i*y i+x j*y j) (by
    rw [d.add,prodD d,prodD d,t.first,t.second,s.first,s.second];ring)
  have g := z.fixed (x i*y j-x j*y i) (by
    rw [d.sub,prodD d,prodD d,t.first,t.second,s.first,s.second];ring)
  simp only [z.law.add,z.law.sub,z.law.mul,a,b,zero_mul,zero_add] at h g
  have c := z.nonzero n le_rfl
  rw [map_add,map_mul,map_mul] at c
  obtain ⟨u,v⟩ := recover_pair c h g
  intro k
  by_cases hi : k=i
  · rwa [hi]
  by_cases hj : k=j
  · rwa [hj]
  exact z.fixed _ (s.rest k hi hj)
end Fields

lemma Rotation.crosses (t : m.Rotation i j D) {r} (a : m.L i-sc r∈J)
    (n : m.L j∉J) (b : m.L i*m.L i+m.L j*m.L j∉J) : Transverse D J := by
  intro E _ _ z
  have u := z.kills _ a
  rw [z.law.sub,z.fixed _ (t.const _),sub_zero] at u
  have v : z.z (m.L j)=0 := by
    have g := z.fixed _ (plane_norm t.change.law t.angular)
    rw [z.law.add,z.law.mul,z.law.mul,u,zero_mul,mul_zero,add_zero,zero_add,
      mul_comm (z.φ (m.L j)),←two_mul] at g
    exact (mul_eq_zero.mp ((mul_eq_zero.mp g).resolve_left (by norm_num))).resolve_right
      (z.nonzero n le_rfl)
  apply determined z.law (fun r => z.fixed _ (t.const r))
  · rintro (k|k)
    · exact Turns.freeze t.change.law t.angular (t.pos .x) z b u v k
    · exact Turns.freeze t.change.law t.angular (t.pos .y) z b u v k
  · rintro (k|k)
    · exact Turns.freeze t.change.law t.angular (t.vel .x) z b u v k
    · exact Turns.freeze t.change.law t.angular (t.vel .y) z b u v k

#print axioms rotate
#print axioms Rotation.crosses
end
end Three.RealPhase.Data
