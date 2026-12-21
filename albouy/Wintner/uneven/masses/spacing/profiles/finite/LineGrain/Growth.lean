module

public import LineGrain.Measure

@[expose] public section
namespace LineGrain
noncomputable section
open LineRadial LineVary LineBuild PowerSeries Finset
variable {K : Type} [Field K] [CharZero K]
variable {I : Type} [Fintype I] {d : Table I K} {y : Flight I (Biv K)} {n : ℕ}

variable {k : ℤ} {x a : PS K}

lemma stepCap (v : Budget k x) (f : Budget k a) (s t : Biv K) (h : 0 < n) :
    Cap ((n:ℤ)-k) (coeff (n+1) (update (liftBank K) s t x a)) := by
  rw [next_update _ h]
  have q : Cap 0 (2-(n:Biv K)*((n:Biv K)-1)) :=
    Cap.two.sub ((Cap.nat _).times ((Cap.nat _).sub Cap.one))
  exact (issued _).times ((q.times (v n)).add (Cap.two.times (f n)))

lemma stepBudget {s t : Biv K} (u : Cap (0-k) s) (m : Cap (1-k) t)
    (v : Budget k x) (f : Budget k a) :
    Budget k (update (liftBank K) s t x a) := by
  intro n
  cases n with
  | zero => rw [(seed_update _).1,Nat.cast_zero];exact u
  | succ n =>
    rcases n.eq_zero_or_pos with r|r
    · rw [r,(seed_update _).2,Nat.cast_one]; exact m
    exact (stepCap v f s t r).raise (by omega)

lemma Guard.base (a : Guard y) (d : Table I K) :
    Cost 0 (advanceBody (liftBank K) (push pin d) y).u := by
  have t:=a.u
  exact ⟨stepBudget Cap.one (Cap.zero _) t.x (a.force t d d.ax),
         stepBudget (Cap.zero _) (Cap.zero _) t.y (a.force t d d.ay),
         stepBudget (Cap.zero _) (Cap.zero _) t.z (a.force t d d.az)⟩

lemma Guard.cross (a : Guard y) (d : Table I K) :
    Cost 1 (advanceBody (liftBank K) (push pin d) y).m := by
  have t:=a.m
  exact ⟨stepBudget (Cap.zero _) (Cap.zero _) t.x (a.force t d d.ax),
         stepBudget (Cap.zero _) Cap.one t.y (a.force t d d.ay),
         stepBudget (Cap.zero _) (Cap.zero _) t.z (a.force t d d.az)⟩

lemma Guard.normal (a : Guard y) (d : Table I K) :
    Cost 1 (advanceBody (liftBank K) (push pin d) y).z := by
  have t:=a.z
  exact ⟨stepBudget (Cap.zero _) Cap.one t.x (a.force t d d.ax),
         stepBudget (Cap.zero _) (Cap.zero _) t.y (a.force t d d.ay),
         stepBudget (Cap.zero _) (Cap.zero _) t.z (a.force t d d.az)⟩

def run (d : Table I K) := step (liftBank K) (push pin d) (width K) (height K)

lemma Guard.next (a : Guard y) (d : Table I K) : Guard (run d y) :=
  ⟨a.base d,a.cross d,a.normal d,fun i=>invCost (bound_rad
    (y:=advanceBody (liftBank K) (push pin d) y) d (a.base d) (a.cross d) (a.normal d) i)⟩

lemma guard_all (d : Table I K) (n : ℕ) : Guard ((run d)^[n] (emptyFlight I (Biv K))) := by
  induction n with
  | zero => exact Guard.empty _
  | succ n h =>
    rw [Function.iterate_succ_apply']
    exact h.next d

omit [CharZero K] in
lemma fill {u : Triple (PS K)} {v : ℕ → Triple (PS K)}
    (l : ∀ n, Together n u (v n)) (g : ∀ n, Cost k (v n)) : Cost k u := by
  constructor
  · intro n
    rw [(l n).xeq n le_rfl]
    exact (g n).x n
  · intro n
    rw [(l n).yeq n le_rfl]
    exact (g n).y n
  · intro n
    rw [(l n).zeq n le_rfl]
    exact (g n).z n

theorem guard (d : Table I K) : Guard (universal d) := by
  have l (n : ℕ) : Same n (universal d) ((run d)^[line n] (emptyFlight I (Biv K))) :=
    (contract (liftBank K) (push pin d) (width K) (height K)).buffer _ _
  refine ⟨fill (fun i=>(l i).u) (fun i=>(guard_all d (line i)).u),
    fill (fun i=>(l i).m) (fun i=>(guard_all d (line i)).m),
    fill (fun i=>(l i).z) (fun i=>(guard_all d (line i)).z),?_⟩
  intro i n
  rw [(l n).f i n le_rfl]
  exact (guard_all d (line n)).f i n

end

end LineGrain
