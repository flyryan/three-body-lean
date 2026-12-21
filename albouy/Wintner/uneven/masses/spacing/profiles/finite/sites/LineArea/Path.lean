module

public import LineArea.Edge

@[expose] public section
namespace LineArea
noncomputable section
open scoped Matrix Classical
open LineJet Finset


/-- Remove the determinant constraint so the recurrence can be evaluated
at parameters that do not give a motion in a plane. -/
structure Steps (s : Data) (x : Positions) : Prop where
  start : ∀ c, x c 0 = basis c
  speed : ∀ c, x c 1 = LineJet.next s c
  step : ∀ c i n, 0<n → x c (n+1) i =
    ((n:ℝ)*((n:ℝ)+1))⁻¹ * s.a *
    (s.obs i (loadTerm s x n c) + shift n*s.rate*x c n i)

variable {s : Data} {x y : Positions} {n : ℕ}

def Prefix (x y : Positions) (n : ℕ) : Prop := ∀ c k, k≤n → x c k=y c k

lemma Prefix.shorten {k : ℕ} (h : Prefix x y n) (t : k≤n) : Prefix x y k :=
  fun c j l=>h c j (l.trans t)

lemma Prefix.norm (h : Prefix x y n) (s : Data) (u v : ℝ) :
    normSq s x u v n=normSq s y u v n := by
  have q (c : Slot) : normTerm (x c) u v n=normTerm (y c) u v n := by
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    rw [h c i (by omega),h c _ (by omega)]
  rw [normSq,normSq,q,q,q]

lemma Prefix.factor (h : Prefix x y n) (s : Data) (u v : ℝ) :
    factorAt s x n u v=factorAt s y n u v := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [factorAt]
    | succ n =>
      rw [factorAt,factorAt]
      apply sum_congr rfl
      intro j l
      rw [mem_range] at l
      rw [(h.shorten (k:=j+1) (by omega)).norm,ih (n-j) (by omega) (h.shorten (by omega))]

lemma Prefix.load (h : Prefix x y n) (s : Data) (c : Slot) :
    loadTerm s x n c=loadTerm s y n c := by
  funext u v
  apply sum_congr rfl
  intro k b
  rw [mem_range] at b
  rw [(h.shorten (k:=k) (by omega)).factor,h c _ (by omega)]

def toOrder (s : Data) : ℕ → Positions
  | 0 => fun c n=>if n=0 then basis c else LineJet.next s c
  | k+1 =>
    let x:=toOrder s k
    fun c n => if n≤k+1 then x c n else
      fun i => (((k+1:ℕ):ℝ)*(((k+1:ℕ):ℝ)+1))⁻¹ * s.a *
        (s.obs i (loadTerm s x (k+1) c) + shift (k+1)*s.rate*x c (k+1) i)

lemma fixed (s : Data) (n j k : ℕ) (h : j≤k) (l : n≤j+1) (c : Slot) :
    toOrder s k c n=toOrder s j c n := by
  induction k, h using Nat.le_induction with
  | base => rfl
  | succ k h ih =>
    rw [toOrder]
    exact (ite_eq_left (show n≤k+1 by omega)).trans ih

def path (s : Data) : Positions := fun c n=>toOrder s n c n

lemma reads (s : Data) (k : ℕ) : Prefix (path s) (toOrder s k) (k+1) := by
  intro c n l
  rcases le_total n k with a|a
  · exact (fixed s n n k a (by omega) c).symm
  exact fixed s n k n a l c

lemma steps (s : Data) : Steps s (path s) := by
  constructor
  · intro c
    exact (reads s 0 c 0 (by omega)).trans rfl
  · intro c
    exact (reads s 0 c 1 (by omega)).trans rfl
  intro c i n l
  obtain _|n := n
  · omega
  have p:=reads s n
  rw [reads s (n+1) c _ (by omega),p.load,p c _ le_rfl,toOrder]
  exact congrFun (ite_eq_right (show ¬n+1+1≤n+1 by omega)) i

lemma Steps.unique (h : Steps s x) (b : Steps s y) : x=y := by
  have k (n : ℕ) : Prefix x y n := by
    induction n with
    | zero =>
      rintro c i w
      rw [Nat.eq_zero_of_le_zero w,h.start,b.start]
    | succ n ih =>
      intro c i w
      by_cases q : i≤n
      · exact ih _ _ q
      rw [show i=n+1 by omega]
      by_cases e : n=0
      · rw [e,h.speed,b.speed]
      funext j
      rw [h.step _ _ _ (by omega),b.step _ _ _ (by omega),ih.load,ih c n le_rfl]
  exact funext fun c=>funext fun n=>k n c n le_rfl

lemma vanishes (q : Law s x) (n : ℕ) : LineJet.count (path s) n=0 := by
  rw [(steps s).unique ⟨q.start,q.speed,q.step⟩]
  exact q.planar n

end

end LineArea
