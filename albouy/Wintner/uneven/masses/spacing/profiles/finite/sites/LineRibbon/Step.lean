module

public import LineRibbon.Indices

@[expose] public section
namespace LineRibbon
noncomputable section
open scoped Matrix Classical
open LineJet LineJet.Expr Finset


/-- Higher moments change only the projection in the Newton step. -/
def solve (p : Plan) (q : Blocks) (v : Expr) (n : ℕ) (c i : Slot) :=
  gain n*p.a*(reduce (fun k=>p.map k i) v+drift n*p.rate*q c n i)

def increment (p : Plan) (q : Tape) (n : ℕ) : Tape :=
  let J:=links p q n
  let v:=raw q.block J (n+1)
  ⟨fun c=>pushAt (q.block c) (n+1) (solve p q.block (v c) (n+1) c),J,
    q.ok && (safe (v .first) && safe (v .second) && safe (v .third))⟩

def collectRows (p : Plan) : ℕ→Tape
  | 0 => start p
  | n+1 => increment p (collectRows p n) n

def endpoint (p : Plan) (n : ℕ) : Tape :=
  let q:=collectRows p n
  let v:=endPull q n
  ⟨fun c=>pushAt (q.block c) (n+1)
    (if c=.third then solve p q.block v (n+1) .third else triple 0 0 0),
    q.link,q.ok && safe v⟩

def volumeRow (p : Plan) (n : ℕ) := measure (endpoint p n).block (n+3)

variable {E : Env} {p : Plan} {q : Tape} {s : Data} {x : Positions}
  {n k : ℕ} {c i : Slot} {q₀ : Blocks} {J : ℕ→Expr}

lemma valid (h : Rows E p s) (w : Law s x) (g : Encodes E q₀ x n)
    (pos : 0<n) {v : Expr} (b : safe v=true)
    (e : ∀ r d,val (edge E r d) v=loadTerm s x n c r d) (i : Slot) :
    Pure E (solve p q₀ v n c i) (x c (n+1) i) := by
  intro r d
  have a : (fun u z=>val (edge E u z) v)=loadTerm s x n c:=funext fun u=>funext (e u)
  rw [w.step _ _ _ pos,solve,eval_mul,eval_mul,eval_gain,h.a r d,eval_add,
    reduction h i r d b,a,eval_mul,eval_mul,eval_drift _ pos,h.rate r d,g c n le_rfl i r d]

lemma grows (h : Rows E p s) (w : Law s x) (g : Accurate E q s x n)
    (z : (increment p q n).ok=true) : Accurate E (increment p q n) s x (n+1) := by
  have a:=accurate_links h.toSeeds g
  have b : ∀ c,safe (raw q.block (links p q n) (n+1) c)=true := by
    simp only [increment,Bool.and_eq_true] at z
    rintro (_|_|_)
    · exact z.2.1.1
    · exact z.2.1.2
    · exact z.2.2
  refine ⟨?_,a⟩
  intro c j hj i
  by_cases d : j≤n+1
  · simp only [increment,pushAt,ite_eq_left d]
    exact g.body c j d i
  have v : j=n+1+1:=by omega
  subst j
  simp only [increment,pushAt,ite_eq_right (Nat.not_succ_le_self _)]
  exact valid h w g.body (by omega) (b c) (eval_raw g.body a c) i

lemma covered (h : Rows E p s) (w : Law s x) (z : (collectRows p n).ok=true) :
    Accurate E (collectRows p n) s x n := by
  induction n with
  | zero => exact first_match h.toSeeds w
  | succ n ih =>
    exact grows h w (ih ((Bool.and_eq_true _ _).mp z).1) z

lemma matching (h : Rows E p s) (w : Law s x)
    (z : (endpoint p n).ok=true) :
    Encodes E (endpoint p n).block x (n+1) ∧
    (∀ i,Pure E ((endpoint p n).block .third (n+2) i) (x .third (n+2) i)) := by
  simp only [endpoint,Bool.and_eq_true] at z
  have g:=covered h w z.1
  constructor
  · intro c j a i
    simp only [endpoint,pushAt,ite_eq_left a]
    exact g.body _ _ a _
  intro i
  simp only [endpoint,pushAt,ite_eq_right (Nat.not_succ_le_self _),ite_true]
  exact valid h w g.body (Nat.succ_pos _) z.2 (last_edge w g) i

end

end LineRibbon
