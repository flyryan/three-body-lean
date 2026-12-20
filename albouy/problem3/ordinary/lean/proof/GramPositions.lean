import GramLengths

/-! Which position restrictions survive forgetting the frame? For a
rotation-stable prime exactly the mutual distance restrictions do. -/
namespace Three.RealPhase.Data.Shape
noncomputable section
open MvPolynomial Symmetry Restriction Family
variable {m : Data} {ℓ : V ℝ} {h : ℝ} {S T : Set Snapshot}

lemma turn_square (ω : V ℝ) (e) : Pos.turn ω (RealPhase.square e)=0 := by
  have x : Xd∈Pos.cols := pos.hx
  have y : Yd∈Pos.cols := pos.hy
  cases e with
  | x => exact (Pos.model ω).dot x x
  | y => exact (Pos.model ω).dot y y
  | z =>
    change Pos.turn ω ((Xd+Yd) ⋆₃ (Xd+Yd))=0
    rw [add_dot,dot_add,dot_add,(Pos.law _).add,(Pos.law _).add,(Pos.law _).add,
      (Pos.model ω).dot x x,(Pos.model ω).dot x y,(Pos.model ω).dot y x,
      (Pos.model ω).dot y y,zero_add,zero_add]

lemma square_fixed (ω : V ℝ) : ∀ f∈squared.range, Pos.turn ω f=0 := by
  rintro _ ⟨f,rfl⟩
  induction f using MvPolynomial.induction_on with
  | C r => rw [squared,eval₂Hom_C,Pos.const]
  | add p q u v => rw [map_add,(Pos.law _).add,u,v,add_zero]
  | mul_X p e k =>
    rw [map_mul,prodD (Pos.law _),k,zero_mul,zero_add,squared,eval₂Hom_X',turn_square,mul_zero]

lemma pos_action (s : S ⊆ m.shell h ℓ) (v : rotations m S) (ω) :
    pos.Action (positionEquations S) squared.range (C ∘ ω) := by
  refine ⟨Pos.turn ω,⟨Pos.law ω,Pos.const ω,fun _ i => Pos.turns ω i,?_⟩,square_fixed ω⟩
  obtain ⟨D,a⟩ := m.spin ω
  rw [Tilt.proj_eq (m:=m) (fun _ k => (s k).1)]
  intro f k
  change embedQ (Pos.turn ω f)∈equationsOf S
  rw [←Pos.equivariant a]
  exact v ω D a _ k

lemma pos_point (b : ¬lengths S) : ∃ r : Snapshot,
    pos.Point (positionEquations S) (eval r.1.pair) := by
  have w : Agrees squared.range (positionEquations S) ⊥ :=
    not_not.mp (fun n => b (criterion_lengths.mpr n))
  by_contra k
  have u : (Xd ×₃ Yd) ⋆₃ (Xd ×₃ Yd)∈positionEquations S := by
    intro r g
    have n : (eval r.1.pair ∘ Xd) ×₃ (eval r.1.pair ∘ Yd)=0 := by
      by_contra t
      exact k ⟨r,fun _ => eval_C _,fun _ z => z r g,t⟩
    rw [map_dot,map_cross,n,zero_dot]
  have n : (Xd ×₃ Yd) ⋆₃ (Xd ×₃ Yd)=0 := Ideal.mem_bot.mp (w _ position_pairs.det u)
  let v := pack (unit 0 : V ℝ) (unit 1)
  have a : eval v ∘ Xd=unit 0 := funext fun i => at_x v i
  have c : eval v ∘ Yd=unit 1 := funext fun i => at_y v i
  have t := congrArg (eval v) n
  rw [map_dot,map_cross,a,c,map_zero] at t
  norm_num [unit,cross,dot3] at t

theorem in_positions (s : S ⊆ m.shell h ℓ) (p : (cartEquations S).IsPrime)
    (v : rotations m S) : lengths S ↔ positionRelation S := by
  constructor
  · intro b
    by_contra n
    exact criterion_lengths.mp b (fun _ _ k => no_positions.mp n ▸ k)
  intro b
  by_contra n
  obtain ⟨r,k⟩ := pos_point n
  have j : ⊥ < positionEquations S :=
    bot_lt_iff_ne_bot.mpr (fun t => no_positions.mpr t b)
  exact n (criterion_lengths.mpr (Gram.Coordinates.full k (Tilt.pos_prime s p)
    Ideal.isPrime_bot j position_pairs (pos_action s v)))

#print axioms in_positions
end
end Three.RealPhase.Data.Shape
