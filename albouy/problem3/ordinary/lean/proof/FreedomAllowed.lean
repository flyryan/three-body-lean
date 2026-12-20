import FreedomBarrier

/-! A transverse linear velocity test forces a further height drop
when the compatible momentum quadratic form is positive. -/
namespace Three.RealPhase.Data.Freedom
noncomputable section
open Restriction MvPolynomial
variable {P : Ideal Phase} {m : Data} {h : ℝ} {ℓ : V ℝ}
variable {S : Set Snapshot}

variable {a b c e : V Phase} {q : Poly ℝ}
set_option maxHeartbeats 700000 in
lemma curvature (k : Full m h ℓ P)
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
  refine Freedom.barrier k g i t (fun _ => derivVec_C _ _) zf d zb l ?_ ?_ ?_ ?_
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


lemma first_zero (k : Full m h ℓ P) (p : P∈(equationsOf S).minimalPrimes)
    (ok : ∀ r∈S, m.Valid r) (g : m.derivative (C (pos q))∈P) :
    first m (m.derivative (C (pos q)))∈P := by
  by_contra n
  let f := m.derivative (C (pos q))
  let d := first m f
  let e := last m f
  have t := curvature k fixed_x fixed_zero fixed_zero fixed_y g n
    (fun i => by change first m (m.errL ℓ i)∈P;rw [first_L];exact P.zero_mem)
    (fun i => by change last m (m.errL ℓ i)∈P;rw [last_L];exact P.zero_mem)
  have u : d^2*(m.c22*(Ycol ⋆₃ Ycol))-d*e*
      (-(m.c12*(Ycol ⋆₃ Xcol)) + -(m.c12*(Xcol ⋆₃ Ycol)))+
      e^2*(m.c11*(Xcol ⋆₃ Xcol))∈P := by
    dsimp only at t
    have v (a b) : m.impulse a b (m.impulse Xcol 0 (m.H-sc h))=_ := H₁ m h a b
    have w (a b) : m.impulse a b (m.impulse 0 Ycol (m.H-sc h))=_ := H₂ m h a b
    simp only [v,w,zero_dot,mul_zero,sub_zero,zero_sub] at t
    exact t
  obtain ⟨r,y,b,c⟩ := Restriction.detect p u (show d∉P from n)
  have v : observe (relative r) ∘ Ycol≠0 := by
    intro a
    have j := ((root_unit .y).mul (root_unit .y)).map (observe (relative r))
    rw [root_square,map_dot,show observe (relative r) ∘ edgeP .y=0 from a,zero_dot] at j
    exact j.ne_zero rfl
  simp only [map_add,map_sub,map_mul,map_pow,map_neg,c11,c12,c22,read_scalar (ok _ y),map_dot] at b
  exact (positive m _ _ c v (e:=observe (relative r) e)).ne' b

theorem allowed (k : Full m h ℓ P) (p : P∈(equationsOf S).minimalPrimes)
    (ok : ∀ r∈S, m.Valid r) (g : m.derivative (C (pos q))∈P)
    (fa : fixed m a) (fb : fixed m b) (l : ∀ i, m.impulse a b (m.errL ℓ i)∈P) :
    m.impulse a b (m.derivative (C (pos q)))∈P := by
  by_contra n
  have t := curvature k fa fb fixed_x fixed_zero g n l
    (fun i => by change first m (m.errL ℓ i)∈P;rw [first_L];exact P.zero_mem)
  let f := m.derivative (C (pos q))
  let D := m.impulse a b
  let E := first m
  let H := m.H-sc h
  have w : E f∈P := first_zero k p ok g
  change (D f)^2*E (E H) - D f*E f*(E (D H)+D (E H)) + (E f)^2*D (D H)∈P at t
  have u : (D f)^2*E (E H)∈P := by
    have a := P.sub_mem t (P.mul_mem_right (D (D H)) (P.pow_mem_of_mem w 2 (by decide)))
    have b := P.add_mem a (P.mul_mem_right (E (D H)+D (E H)) (P.mul_mem_left (D f) w))
    simpa only [add_sub_cancel_right,sub_add_cancel] using b
  exact k.prime.mul_notMem (fun z => n (k.prime.mem_of_pow_mem 2 z)) (x_out k.prime) u


end
end Three.RealPhase.Data.Freedom
