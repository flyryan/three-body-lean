import ConstraintDrop

/-! A real point can detect simultaneous vanishing and nonvanishing
at a minimal prime. This supplies positivity without a generic order. -/
namespace Three.RealPhase.Data.Restriction
noncomputable section
open MvPolynomial

variable {P : Ideal Phase} {m : Data} {h : ℝ} {ℓ : V ℝ}
variable {S : Set Snapshot} {a b c e : V Phase}
lemma detect (q : P∈(equationsOf S).minimalPrimes) {u v : Phase} (i : u∈P) (n : v∉P) :
    ∃ r∈S, observe (relative r) u=0 ∧ observe (relative r) v≠0 := by
  obtain ⟨k,g,w,t⟩ := multiple_power q i
  have z := q.1.1.mul_notMem w n
  by_contra! no
  apply z
  apply q.1.2
  rintro _ ⟨r,s,rfl⟩
  rw [map_mul]
  by_cases l : observe (relative r) g=0
  · rw [l,zero_mul]
  have b := t _ (Set.mem_image_of_mem relative s)
  rw [map_mul,map_pow] at b
  have u0 : observe (relative r) u=0 :=
    Classical.byContradiction fun y => mul_ne_zero l (pow_ne_zero k y) b
  rw [no r s u0,mul_zero]

def bend (D E : Phase → Phase) (f : Phase) : Phase → Phase :=
  fun t => D f*E t-E f*D t

lemma bend_sq {D E : Phase → Phase} {f}
    (d : Law D) (z : Law E) (dd : D (D f)=0) (ed : E (D f)=0)
    (de : D (E f)=0) (ee : E (E f)=0) (g : Phase) :
    bend D E f (bend D E f g)=
    (D f)^2*E (E g) - D f*E f*(E (D g)+D (E g)) + (E f)^2*D (D g) := by
  simp only [bend,d.sub,z.sub,prodD d,prodD z,dd,ed,de,ee]
  ring

set_option maxHeartbeats 700000 in
lemma curvature (k : Low m h ℓ P)
    (fa : fixed m a) (fb : fixed m b) (fc : fixed m c) (fe : fixed m e)
    {q : Poly ℝ} (g : m.derivative (C (pos q))∈P)
    (d : m.impulse a b (m.derivative (C (pos q)))∉P)
    (l : ∀ i, m.impulse a b (m.errL ℓ i)∈P)
    (w : ∀ i, m.impulse c e (m.errL ℓ i)∈P) :
    let D := m.impulse a b
    let E := m.impulse c e
    let B := m.derivative (C (pos q))
    let H := m.H-sc h
    (D B)^2*E (E H) - D B*E B*(E (D H)+D (E H)) + (E B)^2*D (D H)∈P := by
  let D := m.impulse a b
  let E := m.impulse c e
  let B := m.derivative (C (pos q))
  let Z := bend D E B
  have i : Law D := m.impulse_law _ _
  have j : Law E := m.impulse_law _ _
  have t : Law Z := (j.scale (D B)).minus (i.scale (E B))
  have r (u v) : m.impulse u v (D B)=0 := second_B fa fb _ _ _
  have s (u v) : m.impulse u v (E B)=0 := second_B fc fe _ _ _
  have p (u v) (n) : m.impulse u v (D (m.errL ℓ n))=0 := second_L fa fb _ _ _
  have o (u v) (n) : m.impulse u v (E (m.errL ℓ n))=0 := second_L fc fe _ _ _
  have m0 (x y : Phase) (dx : D x=0) (ex : E x=0) (dy : D y=0) (ey : E y=0) :
      Z (x*y)=0 := by
    change D B * E (x*y) - E B * D (x*y)=0
    rw [prodD i,prodD j,dx,ex,dy,ey]
    ring
  dsimp only
  rw [←bend_sq i j (r a b) (r c e) (s a b) (s c e)]
  have zf (y : domain) : Z (C y)=0 := by
    change D B*E (C y)-E B*D (C y)=0
    rw [show D (C y)=0 from derivVec_C _ _,show E (C y)=0 from derivVec_C _ _]
    ring
  have zb : Z B=0 := sub_eq_zero.mpr (mul_comm _ _)
  refine barrier k g i t (fun _ => derivVec_C _ _) zf d zb l ?_ ?_ ?_ ?_
  · intro n
    exact P.sub_mem (P.mul_mem_left _ (w n)) (P.mul_mem_left _ (l n))
  · exact p a b
  · intro n
    change D B * E (D _) - E B * D (D _)=0
    rw [show E (D (m.errL ℓ n))=0 from p c e n,show D (D (m.errL ℓ n))=0 from p a b n]
    ring
  · intro n
    change Z (D B*E (m.errL ℓ n)-E B*D (m.errL ℓ n))=0
    rw [t.sub,m0 _ _ (r a b) (r c e) (o a b n) (o c e n),
      m0 _ _ (s a b) (s c e) (p a b n) (p c e n),sub_zero]


end
end Three.RealPhase.Data.Restriction
