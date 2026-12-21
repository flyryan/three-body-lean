module

public import LineGrain.Order

@[expose] public section
namespace LineGrain
noncomputable section
open LineRadial LineVary LineBuild PowerSeries Finset
variable {K : Type} [Field K] [CharZero K]
variable {I : Type} [Fintype I] {d : Table I K} {y : Flight I (Biv K)} {n : ℕ}

structure Cost (k : ℤ) (q : Triple (PS K)) : Prop where
  x : Budget k q.x
  y : Budget k q.y
  z : Budget k q.z

structure Guard (y : Flight I (Biv K)) : Prop where
  u : Cost 0 y.u
  m : Cost 1 y.m
  z : Cost 1 y.z
  f (i : I) : Budget 0 (y.f i)

variable {k : ℤ} {q : Triple (PS K)}
omit [CharZero K] in
lemma Cost.empty (k : ℤ) : Cost k (rest (PS K)) :=
  ⟨Budget.zero k,Budget.zero k,Budget.zero k⟩

omit [CharZero K] in
lemma Guard.empty (I : Type) : Guard (emptyFlight I (Biv K)) :=
  ⟨Cost.empty 0,Cost.empty 1,Cost.empty 1,fun _=>Budget.zero 0⟩

omit [Fintype I] [CharZero K] in
lemma Cost.edge (a : Cost k q) (d : Table I K) (i : I) :
    Budget k (lane (push pin d) q i) :=
  (a.x.add (Budget.pin_mul (d.t i) a.y)).add (Budget.pin_mul (d.s i) a.z)

omit [Fintype I] [CharZero K] in
lemma bound_rad (d : Table I K) (u : Cost 0 y.u) (m : Cost 1 y.m) (z : Cost 1 y.z) (i : I) :
    Budget 0 (rad (push pin d) y (width K) (height K) i) := by
  rw [rad]
  exact ((u.edge d i).sq.add
    (Budget.factor Cap.wide (m.edge d i).sq (by decide))).add
    (Budget.factor Cap.high (z.edge d i).sq (by decide))

omit [CharZero K] in
lemma Guard.force (a : Guard y) (b : Cost k q) (d : Table I K) (c : I→K) :
    Budget k (scan (fun i=>pin (c i)) (load (push pin d) y q)) := by
  rw [scan]
  exact Budget.sum _ (fun i _=>Budget.pin_mul _ ((b.edge d i).prod (a.f i) (by omega)))

omit [CharZero K] in
lemma weight (K : Type) [Field K] (n j : ℕ) :
    Cap 0 (2*((n-j:ℕ):Biv K)+3*((j+1:ℕ):Biv K)) :=
  (Cap.two.times (Cap.nat _)).add (Cap.three.times (Cap.nat _))

lemma invCost {v : PS K} (h : Budget 0 v) :
    Budget 0 (inverse (liftBank K) v) := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i prev =>
    cases i with
    | zero =>
      rw [rec_zero]
      exact Cap.one
    | succ n =>
      rw [rec_step]
      apply Cap.times (issued _).neg
      apply Cap.sum
      intro j b
      have:=mem_range.mp b
      exact ((weight K n j).times (h (j+1))).prod (prev (n-j) (by omega)) (by omega)

end

end LineGrain
