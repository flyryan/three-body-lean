module

public import ThreeBody.SpaceFlyoutCoulombImpactSeriesCentral

/-! # Taylor coefficients of the two Jacobi vectors
The Euler equations give a triangular recursion in vector space. Only the
radial component of the inner vector occurs at the unknown order. -/

@[expose] public section
noncomputable section
namespace ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.TaylorVector

open Filter
open scoped Topology RealInnerProductSpace

variable {X Y Z : ℝ → E} {s t : ℝ → ℝ} {a b c : Coeff}

private lemma sum_terms {f : Fin 3 → ℝ → ℝ} {w : Fin 3 → Coeff}
    (h : ∀ i, Expands (f i) (w i)) :
    Expands (fun u => ∑ i, f i u) (fun n => ∑ i, w i n) := by
  simp only [Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)

abbrev basis := EuclideanSpace.basisFun (Fin 3) ℝ

/-- A Taylor coefficient in the original Euclidean space. -/
def coeff (X : ℝ → E) (n : ℕ) : E :=
  ∑ i, term (fun u => ⟪basis i, X u⟫) n • basis i

lemma project (h : AnalyticAt ℝ X 0) (z : E) :
    Expands (fun u => ⟪z,X u⟫) (fun n => ⟪z,coeff X n⟫) := by
  have p := sum_terms fun i =>
    (expand_dot (analyticAt_const (v := basis i)) h).scale ⟪z,basis i⟫
  simp only [OrthonormalBasis.sum_inner_mul_inner] at p
  convert p using 1
  funext n
  simp only [coeff, inner_sum, real_inner_smul_right, mul_comm]

lemma zero (h : AnalyticAt ℝ X 0) : coeff X 0 = X 0 := by
  exact ext_inner_left ℝ fun z => (project h z).at_zero

def pairing (x y : ℕ → E) (n : ℕ) :=
  ∑ i ∈ Finset.range (n+1), ⟪x i,y (n-i)⟫

lemma pair (hx : AnalyticAt ℝ X 0) (hy : AnalyticAt ℝ Y 0) :
    Expands (fun u => ⟪X u,Y u⟫) (pairing (coeff X) (coeff Y)) := by
  have p := sum_terms fun i => (project hx (basis i)).mul (project hy (basis i))
  simp only [fun i u => real_inner_comm (X u) (basis i), OrthonormalBasis.sum_inner_mul_inner] at p
  convert p using 1
  funext n
  simp only [pairing, convolution, fun i k => real_inner_comm (coeff X k) (basis i)]
  rw [Finset.sum_comm (s := Finset.univ)]
  simp only [OrthonormalBasis.sum_inner_mul_inner]

lemma weighted (hz : AnalyticAt ℝ Z 0) (v : E)
    (p : Expands (fun u => ⟪v,Z u⟫) a) :
    Expands (fun u => ⟪v,euler Z u⟫) (weight a) := by
  have r := expand_dot (analyticAt_const (v:=v)) (euler_analytic hz)
  refine ⟨r.reg, r.congr p.delta ?_⟩
  filter_upwards [dot_delta (analyticAt_const (v:=v)) hz] with u hu
  rw [hu]
  simp [euler]

/-- The product of a scalar force series and a vector series. -/
def product (a : Coeff) (x : ℕ → E) (n : ℕ) : E :=
  ∑ i ∈ Finset.range (n+1), a i • x (n-i)

lemma distribute (v : E) (x : ℕ → E) (n : ℕ) :
    ⟪v,product a x n⟫ = convolution a (fun k => ⟪v,x k⟫) n := by
  simp only [product, convolution, inner_sum, real_inner_smul_right]

/-- One indicial equation covers both vectors. -/
lemma equation (hz : AnalyticAt ℝ Z 0) (hx : AnalyticAt ℝ X 0) (hy : AnalyticAt ℝ Y 0)
    (ha : Expands s a) (hb : Expands t b) (v : ℝ)
    (law : ∀ᶠ u in 𝓝[≠] (0:ℝ), euler (euler Z) u =
      v • euler Z u + s u • X u + t u • Y u) (n : ℕ) :
    ((n:ℝ)*(n-v)) • coeff Z n = product a (coeff X) n + product b (coeff Y) n := by
  apply ext_inner_left ℝ
  intro w
  have p := weighted hz w (project hz w)
  have r := weighted (euler_analytic hz) w p
  have h := congrFun (r.congr (((p.scale v).add (ha.mul (project hx w))).add
    (hb.mul (project hy w))) (by
      filter_upwards [law] with u hu
      rw [hu]
      simp only [inner_add_right, real_inner_smul_right])) n
  rw [real_inner_smul_right, inner_add_right, distribute, distribute]
  unfold weight at h
  linarith only [h]

variable {n : ℕ} {m : Constants} {r : Rows} {x y : ℕ → E}

/-- The terms of a coefficient product which use only positive, earlier orders. -/
def inside (a : Coeff) (x : ℕ → E) (n : ℕ) :=
  ∑ i ∈ Finset.range (n-1), a (i+1) • x (n-(i+1))

def cross (x : ℕ → E) (n : ℕ) :=
  ∑ i ∈ Finset.range (n-1), ⟪x (i+1),x (n-(i+1))⟫

lemma split (hn : 0<n) (h : a 0=0) :
    product a x n = a n • x 0 + inside a x n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [product,Finset.sum_range_succ,Finset.sum_range_succ',inside]
  simp only [Nat.succ_eq_add_one,Nat.sub_self,Nat.add_sub_cancel,h,zero_smul,zero_add,add_comm]

lemma length (hn : 0<n) : pairing x x n = 2*⟪x 0,x n⟫ + cross x n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [pairing,Finset.sum_range_succ,Finset.sum_range_succ',cross]
  simp only [Nat.succ_eq_add_one,Nat.sub_self,Nat.sub_zero,Nat.add_sub_cancel]
  rw [real_inner_comm (x 0)]
  ring

/-- The inner force with the coefficient still to be found set equal to zero. -/
def force (m : Constants) (r : Rows) (x y : ℕ → E) (n : ℕ) : E :=
  ((3*cross x n + r.low m n) • x 0 + inside (r.coreF m) x n) +
    (r.tiltF m n • y 0 + inside (r.tiltF m) y n)

lemma restore (hn : 0<n) (hp : Reciprocal r.a r.p) (ha : r.a=pairing x x)
    (h₀ : r.a 0=1) :
    product (r.coreF m) x n + product (r.tiltF m) y n =
      (6*⟪x 0,x n⟫) • x 0 + force m r x y n := by
  have hk : r.coreF m 0=0 := by norm_num [Rows.coreF,constant,offset,hp.initial]
  have ht : r.tiltF m 0=0 := by norm_num [Rows.tiltF,offset]
  have hd : r.coreF m n = 3*r.a n + r.low m n := by
    rw [Rows.coreF,Rows.low,hp.next h₀ hn,constant,ite_eq_right hn.ne']
    ring
  rw [split hn hk,split hn ht,hd,ha,length hn,force]
  match_scalars <;> ring

/-- Invert dI − 6Π, where Π is the orthogonal projection on the initial ray. -/
def recover (U F : E) (d : ℝ) :=
  d⁻¹ • F + (6*⟪U,F⟫ / (d*(d-6))) • U

lemma solve {U F z : E} {d : ℝ} (hu : ‖U‖=1) (hd : d≠0) (he : d-6≠0)
    (h : d • z = (6*⟪U,z⟫) • U + F) : z=recover U F d := by
  have t := congrArg (fun w => ⟪U,w⟫) h
  simp only [real_inner_smul_right,inner_add_right,real_inner_self_eq_norm_sq,hu] at t
  have hf : ⟪U,F⟫ = (d-6)*⟪U,z⟫ := by linarith only [t]
  apply smul_right_injective E hd
  dsimp only
  rw [h,recover,hf,smul_add,smul_inv_smul₀ hd,smul_smul,add_comm]
  congr 2
  field_simp

lemma calculate (hn : 0<n) (he : n≠2) (hu : ‖x 0‖=1) (hp : Reciprocal r.a r.p)
    (ha : r.a=pairing x x) (h₀ : r.a 0=1)
    (eq : ((n:ℝ)*(n+1)) • x n = product (r.coreF m) x n + product (r.tiltF m) y n) :
    x n = recover (x 0) (force m r x y n) (n*(n+1)) :=
  solve hu (by positivity) (indicial_ne he) (eq.trans (restore hn hp ha h₀))

/-- At degree two the radial coefficient is set by the size of the pair. -/
lemma resonance (hu : ‖x 0‖=1) (hp : Reciprocal r.a r.p)
    (ha : r.a=pairing x x) (h₀ : r.a 0=1)
    (eq : ∀ n : ℕ, ((n:ℝ)*(n+1)) • x n =
      product (r.coreF m) x n + product (r.tiltF m) y n) :
    x 2 = (r.a 2/2) • x 0 := by
  have hx := calculate (by decide : 0<1) (by decide) hu hp ha h₀ (eq 1)
  norm_num [recover,force,Rows.low,Rows.tiltF,offset,correction,cross,inside] at hx
  have ha₁ : r.a 1=0 := by
    rw [ha,length (by decide : 0<1)]
    norm_num [hx,cross]
  have hf : force m r x y 2=0 := by
    norm_num [force,Rows.low,Rows.tiltF,offset,correction,cross,inside,hx,ha₁]
  have ha₂ : r.a 2 = 2*⟪x 0,x 2⟫ := by
    rw [ha,length (by decide : 0<2)]
    norm_num [cross,hx]
  have t := (eq 2).trans (restore (by decide) hp ha h₀)
  rw [hf,add_zero] at t
  apply smul_right_injective E (by norm_num : (6:ℝ)≠0)
  dsimp only
  norm_num at t
  rw [t,ha₂,smul_smul]
  congr 1
  ring

open Burrau
open Ejection (jacobi)
open RadialPhase (instant)
variable {M : Masses} {D : Set ℝ} {f : ℝ → Triple3}
variable {e τ ℓ R : ℝ} {d : E}

lemma spectator (l : Frame M e D f τ d ℓ R X Y) :
    coeff Y 3 = R⁻¹ • deriv (jacobi M f) τ := by
  apply ext_inner_left ℝ
  intro v
  have h := l.third (analyticAt_const (v:=v))
  rw [(weighted l.ay v (project l.ay v)).coeff,weight] at h
  rw [real_inner_smul_right]
  push_cast at h
  rw [div_eq_mul_inv] at h
  linarith only [h]

/-- The positive orders of both displacement series. -/
def innerStep (m : Constants) (r : Rows) (x y : ℕ → E) (A : ℝ) (n : ℕ) :=
  if n=2 then (A/2) • x 0 else recover (x 0) (force m r x y n) (n*(n+1))

def farStep (m : Constants) (r : Rows) (x y : ℕ → E) (W : E) (n : ℕ) :=
  if n=3 then W else
    ((n:ℝ)*(n-3))⁻¹ • (product (r.recoilF m) x n + product (r.outerF m) y n)

theorem physical (l : Frame M e D f τ d ℓ R X Y) (hn : 0<n) :
    let m := constants M ℓ R
    let r := rows m X Y
    let x := coeff X
    let y := coeff Y
    x n = innerStep m r x y (9*instant M e f τ/(5*ℓ^2)) n ∧
    y n = farStep m r x y (R⁻¹ • deriv (jacobi M f) τ) n := by
  obtain ⟨k,t,p,q,h⟩ := l.ledger
  intro m r x y
  have hu : ‖x 0‖=1 := by rw [show x=coeff X from rfl,zero l.ax,l.x₀,l.unit]
  have hx : r.a=pairing x x := (pair l.ax l.ax).coeff
  have h₀ : r.a 0=1 := by rw [← h.a.coeff,term_zero,real_inner_self_eq_norm_sq,l.x₀,l.unit]; norm_num
  have hi : ∀ j : ℕ, ((j:ℝ)*(j+1)) • x j =
      product (r.coreF m) x j + product (r.tiltF m) y j := by
    intro j
    simpa only [sub_neg_eq_add] using equation l.ax l.ax l.ay h.k h.l (-1)
      (by simpa only [neg_smul,one_smul] using h.inn) j
  constructor
  · rw [innerStep]
    split
    · subst n
      exact (resonance hu h.central hx h₀ hi).trans (by rw [← l.inner_second]; rfl)
    · exact calculate hn ‹n≠2› hu h.central hx h₀ (hi n)
  rw [farStep]
  split
  · subst n
    exact spectator l
  · have he : (n:ℝ)*(n-3)≠0 :=
      mul_ne_zero (by positivity) (sub_ne_zero.mpr (by exact_mod_cast ‹n≠3›))
    rw [← equation l.ay l.ax l.ay h.r h.t 3 h.out n,inv_smul_smul₀ he]

/-- Five entries per order, with no velocities in the table. -/
structure Entry where
  x : E
  y : E
  p : ℝ
  q : ℝ
  s : ℝ

abbrev Table := ℕ → Entry

def weightedVector (x : ℕ → E) (n : ℕ) := (n:ℝ) • x n

lemma velocity (hx : AnalyticAt ℝ X 0) :
    coeff (euler X) = weightedVector (coeff X) := by
  funext n
  apply ext_inner_left ℝ
  intro v
  rw [weightedVector,real_inner_smul_right]
  exact congrFun ((project (euler_analytic hx) v).coeff.symm.trans
    (weighted hx v (project hx v)).coeff) n

/-- All ten dot products, for comparison with the scalar calculation. -/
def scalar (t : Table) : Rows :=
  let x := fun n => (t n).x
  let y := fun n => (t n).y
  let u := weightedVector x
  let v := weightedVector y
  ⟨pairing x x, pairing x y, pairing y y, pairing x u, pairing u y,
   pairing x v, pairing y v, pairing u u, pairing u v, pairing v v,
   fun i => (t i).p, fun i => (t i).q, fun i => (t i).s⟩

def actual (m : Constants) (X Y : ℝ → E) (n : ℕ) : Entry :=
  let r := rows m X Y
  ⟨coeff X n,coeff Y n,r.p n,r.q n,r.s n⟩

lemma compare (hx : AnalyticAt ℝ X 0) (hy : AnalyticAt ℝ Y 0) :
    scalar (actual m X Y) = rows m X Y := by
  simp only [scalar, actual, rows, (pair hx hx).coeff, (pair hx hy).coeff,
    (pair hy hy).coeff, (pair hx (euler_analytic hx)).coeff,
    (pair (euler_analytic hx) hy).coeff, (pair hx (euler_analytic hy)).coeff,
    (pair hy (euler_analytic hy)).coeff, (pair (euler_analytic hx) (euler_analytic hx)).coeff,
    (pair (euler_analytic hx) (euler_analytic hy)).coeff,
    (pair (euler_analytic hy) (euler_analytic hy)).coeff, velocity hx,velocity hy]

/-- Equality at strictly earlier orders. -/
def Before {α : Type} (n : ℕ) (u v : ℕ → α) := ∀ i, i<n → u i=v i

variable {u v : Table}

lemma Before.map {α β : Type} {f g : ℕ → α} (h : Before n f g) (k : α → β) :
    Before n (fun i => k (f i)) (fun i => k (g i)) :=
  fun i hi => congrArg k (h i hi)

lemma Before.dot {z t : ℕ → E} (h : Before n x y) (k : Before n z t) :
    Before n (pairing x z) (pairing y t) := by
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  have := Finset.mem_range.mp hj
  rw [h j (by omega), k (i-j) (by omega)]

lemma Before.side (h : Before n (fun i => (u i).x) (fun i => (v i).x))
    (k : Before n (fun i => (u i).y) (fun i => (v i).y)) (d : ℝ) :
    Before n ((scalar u).side d) ((scalar v).side d) := by
  intro i hi
  simp only [Rows.side,scalar,offset,h.dot h _ (show (i-4)<n by omega),
    h.dot k _ (show (i-2)<n by omega),k.dot k i hi]

lemma Before.correct {p q : Coeff} (h : Before n a b) (k : Before n p q) :
    correction a p n=correction b q n := by
  apply Finset.sum_congr rfl
  intro i hi
  have := Finset.mem_range.mp hi
  rw [h (i+1) (by omega), k (n-(i+1)) (by omega)]

lemma Before.middle (h : Before n a b) (k : Before n x y) :
    inside a x n = inside b y n := by
  apply Finset.sum_congr rfl
  intro i hi
  have := Finset.mem_range.mp hi
  rw [h (i+1) (by omega), k (n-(i+1)) (by omega)]

lemma Before.squares (h : Before n x y) :
    cross x n = cross y n := by
  apply Finset.sum_congr rfl
  intro i hi
  have := Finset.mem_range.mp hi
  rw [h (i+1) (by omega), h (n-(i+1)) (by omega)]

lemma Before.shift {k : ℕ} (hk : 0<k) (h : Before n a b) :
    Before (n+1) (offset k a) (offset k b) := by
  intro i hi
  rw [offset,offset]
  split
  · apply h; omega
  · rfl

lemma Before.linear (h : Before n u v) (f : ℝ → ℝ → ℝ) :
    Before n (fun i => f ((scalar u).q i) ((scalar u).s i))
      (fun i => f ((scalar v).q i) ((scalar v).s i)) := by
  intro i hi
  simp only [scalar,h i hi]

lemma Before.core (h : Before n u v) :
    Before n ((scalar u).coreF m) ((scalar v).coreF m) := by
  intro i hi
  have f := (h.linear fun q s => -9*m.h*m.k*(m.b*s+m.c*q)).shift (by decide : 0<6)
  rw [Rows.coreF,Rows.coreF,f i (by omega)]
  simp only [scalar,h i hi]

lemma Before.low (h : Before n u v) :
    (scalar u).low m n=(scalar v).low m n := by
  have f := (h.linear fun q s => -9*m.h*m.k*(m.b*s+m.c*q)).shift (by decide : 0<6)
  have d := h.map Entry.x
  have e := (d.dot d).correct (h.map Entry.p)
  rw [Rows.low,Rows.low,f n (by omega)]
  rw [show correction (scalar u).a (scalar u).p n =
      correction (scalar v).a (scalar v).p n from e]

def close (m : Constants) (A : ℝ) (t : Table) (n : ℕ) :=
  innerStep m (scalar t) (fun i => (t i).x) (fun i => (t i).y) A n

def far (m : Constants) (W : E) (t : Table) (n : ℕ) :=
  farStep m (scalar t) (fun i => (t i).x) (fun i => (t i).y) W n

lemma Before.close_eq (hn : 0<n) (h : Before n u v) (A : ℝ) :
    close m A u n=close m A v n := by
  have x := h.map Entry.x
  have y := h.map Entry.y
  have ht : Before (n+1) ((scalar u).tiltF m) ((scalar v).tiltF m) :=
    (h.linear fun q s => 9*m.h*(s-q)).shift (by decide)
  have h' : Before n ((scalar u).tiltF m) ((scalar v).tiltF m) :=
    fun i hi => ht i (by omega)
  unfold close innerStep force
  rw [x.squares,h.low,h.core.middle x,ht n (by omega),h'.middle y]
  simp only [h 0 hn]

lemma Before.product_eq (hn : 0<n) (h : Before (n+1) a b) (k : Before n x y)
    (ha : a 0=0) (hb : b 0=0) :
    product a x n=product b y n := by
  have r : Before n a b := fun i hi => h i (by omega)
  rw [split hn ha,split hn hb,h n (by omega),k 0 hn,r.middle k]

lemma Before.far_eq (hn : 0<n) (h : Before n u v) (W : E) :
    far m W u n=far m W v n := by
  have hr : Before (n+1) ((scalar u).recoilF m) ((scalar v).recoilF m) :=
    (h.linear fun q s => 9*m.g*m.b*m.c*m.k*(s-q)).shift (by decide)
  have ho : Before (n+1) ((scalar u).outerF m) ((scalar v).outerF m) :=
    (h.linear fun q s => -9*m.g*(m.b*q+m.c*s)).shift (by decide)
  unfold far farStep
  rw [hr.product_eq hn (h.map Entry.x) (by simp [Rows.recoilF,offset]) (by simp [Rows.recoilF,offset]),
      ho.product_eq hn (h.map Entry.y) (by simp [Rows.outerF,offset]) (by simp [Rows.outerF,offset])]

def inverseStep (a p : Coeff) (n : ℕ) :=
  -(3/2:ℝ)*a n - correction a p n/(2*n)

lemma read_inverse {p q : Coeff} (h : Before (n+1) a b) (k : Before n p q) (hn : 0<n)
    (hb : b 0=1) (rel : Reciprocal b q) : inverseStep a p n = q n := by
  have r : Before n a b := fun i hi => h i (by omega)
  rw [inverseStep,h n (by omega),r.correct k,rel.next hb hn]

/-- Supply the two new vectors before computing the three inverse cubes.
Their placeholders in the provisional row are never read. -/
def advance (m : Constants) (A : ℝ) (W : E) (t : Table) (n : ℕ) : Entry :=
  let x := close m A t n
  let y := far m W t n
  let r := scalar (fun i => if i=n then ⟨x,y,0,0,0⟩ else t i)
  ⟨x,y,inverseStep r.a r.p n, inverseStep (r.side (m.c*m.k)) r.q n,
    inverseStep (r.side (-m.b*m.k)) r.s n⟩

lemma advance_eq (h : Before n u v) (hn : 0<n) (A : ℝ) (W : E)
    (hx : (v n).x=close m A v n) (hy : (v n).y=far m W v n)
    (a₀ : (scalar v).a 0=1) (c₀ : (scalar v).c 0=1)
    (p : Reciprocal (scalar v).a (scalar v).p)
    (q : Reciprocal ((scalar v).side (m.c*m.k)) (scalar v).q)
    (s : Reciprocal ((scalar v).side (-m.b*m.k)) (scalar v).s) :
    advance m A W u n=v n := by
  let w : Table := fun i => if i=n then ⟨(v n).x,(v n).y,0,0,0⟩ else u i
  have hw : Before n w v := by
    intro i hi
    simp only [w, ite_eq_right hi.ne, h i hi]
  have ex : Before (n+1) (fun j => (w j).x) (fun j => (v j).x) := by
    intro i hi
    rcases Nat.lt_succ_iff.mp hi |>.eq_or_lt with rfl|h'
    · simp [w]
    · simp only [hw i h']
  have ey : Before (n+1) (fun j => (w j).y) (fun j => (v j).y) := by
    intro i hi
    rcases Nat.lt_succ_iff.mp hi |>.eq_or_lt with rfl|h'
    · simp [w]
    · simp only [hw i h']
  have side : ∀ d, (scalar v).side d 0=1 := fun d => by simp [Rows.side,offset,c₀]
  unfold advance
  rw [h.close_eq hn,h.far_eq hn,←hx,←hy]
  dsimp only
  change _ = Entry.mk (v n).x (v n).y (v n).p (v n).q (v n).s
  congr 1
  · exact read_inverse (ex.dot ex) (hw.map Entry.p) hn a₀ p
  · exact read_inverse (ex.side ey _) (hw.map Entry.q) hn (side _) q
  · exact read_inverse (ex.side ey _) (hw.map Entry.s) hn (side _) s

/-- A finite construction of the displacement series to the requested order.
Only entries of index at most that order carry information. -/
def build (m : Constants) (A : ℝ) (U V W : E) : ℕ → Table
  | 0 => fun _ => ⟨U,V,1,1,1⟩
  | n+1 =>
    let t := build m A U V W n
    let e := advance m A W t (n+1)
    fun i => if i=n+1 then e else t i

theorem generated (l : Frame M e D f τ d ℓ R X Y) (N : ℕ) :
    let m := constants M ℓ R
    let A := 9*instant M e f τ/(5*ℓ^2)
    let V := R⁻¹ • jacobi M f τ
    let W := R⁻¹ • deriv (jacobi M f) τ
    Before (N+1) (build m A d V W N) (actual m X Y) := by
  intro m A V W
  obtain ⟨_,_,_,_,h⟩ := l.ledger
  induction N with
  | zero =>
    intro i hi
    have : i=0 := by omega
    subst i
    rw [build,actual]
    dsimp only
    rw [zero l.ax,zero l.ay,l.x₀,l.y₀,h.central.initial,h.first.initial,h.second.initial]
  | succ N ih =>
    intro i hi
    rw [build]
    dsimp only
    split
    · subst i
      have h₁ : (rows m X Y).a 0=1 := by
        rw [←h.a.coeff,term_zero,real_inner_self_eq_norm_sq,l.x₀,l.unit]; norm_num
      have h₂ : (rows m X Y).c 0=1 := by
        rw [←h.c.coeff,term_zero,real_inner_self_eq_norm_sq,l.outer_unit]; norm_num
      obtain ⟨h₃,h₄⟩ := physical l (Nat.succ_pos N)
      apply advance_eq ih (Nat.succ_pos N) A W
      all_goals simp only [close,far,compare l.ax l.ay]
      exacts [h₃,h₄,h₁,h₂,h.central,h.first,h.second]
    · exact ih i (by omega)

open Flyout (innerMass outerMass)

/-- The inertia coefficient, of any order, from the two directions,
the spectator velocity, and the inner specific energy at contact. -/
def reading (M : Masses) (ℓ A : ℝ) (P V d : E) (n : ℕ) :=
  let R := ‖P‖
  let u := build (constants M ℓ R) (9*A/(5*ℓ^2)) d (R⁻¹ • P) (R⁻¹ • V) n
  signal (outerMass M*R^2) (innerMass M*ℓ^2) (scalar u) n

lemma sense {n : ℕ} (h : Before (n+1) u v) (I L : ℝ) :
    signal I L (scalar u) n=signal I L (scalar v) n := by
  have x := h.map Entry.x
  have y := h.map Entry.y
  simp only [signal,scalar,offset,x.dot x (n-4) (by omega),y.dot y n (by omega)]

theorem observed {Q V : Triple3} (j : Sight M e D f τ d) (hl : ℓ^3=9*gm M/2)
    (H : MaximalFlight M Q V D f) (ho : Sundman.ordinary Q) (n : ℕ) :
    reading M ℓ (instant M e f τ) (jacobi M f τ) (deriv (jacobi M f) τ) d n =
      term (chart (inertiaAt M f) τ) n := by
  obtain ⟨X,Y,l⟩ := normalized j hl H ho
  rw [reading,l.expansion]
  rw [sense (generated l n), compare l.ax l.ay]

end ThreeBody.Space.Tidal.LongRange.Impact.ContactSeries.TaylorVector
