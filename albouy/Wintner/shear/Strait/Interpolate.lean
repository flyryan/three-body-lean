module

public import Strait.Chord

@[expose] public section
noncomputable section
namespace Strait
open Set Filter Topology Polynomial
open Four Tilt Horizon Beam Finset
open scoped Matrix Classical
local notation "ps" => PowerSeries ℝ
local notation "pc" => (PowerSeries.C (R:=ℝ))
local notation "px" => (PowerSeries.X (R:=ℝ))
local notation "δ" => (PowerSeries.derivative (R:=ℝ))
local notation "atₚ" => (PowerSeries.coeff (R:=ℝ))
variable {ι : Type} {m X Y Z V₀ : ι→ℝ} {i j o a c : ι} {L : Grid ι}
  {u b : Row ι ℝ} {x y z : V ℝ} {I : Set ℝ} {q v : ℝ → Row ι ℝ} {σ : Label → ι}
  {N k ℓ : ℕ} {α β γ r s t : ℝ} {F H K : ι→ι→ℝ} {P B D : ι→ps} {J : ι→ι→ps}
variable {f g d w : ps} {E A : ι→ι→ps}
variable {b₁ b₂ b₃ : ℕ→ℝ}
variable [Fintype ι]

variable {W : Row ι ℝ}

def slice (m X Y : ι→ℝ) (s : ℝ) :=
  mean m X (fun i j => if rel X Y i j=s then 1 else 0)

lemma Lower.chord (h : Lower m X Y L (dirs X Y).card) (s : ℝ) (e : s∈dirs X Y) :
    L.Holds (slice m X Y s) := by
  rw [slice,decompose_edge (sieve (dirs X Y) s) m X Y
    (fun i j hij => (sieve_at s (dir_mem X Y hij)).symm)]
  have b := sieve_bound e
  exact all_lower (k:=_) (fun k hk => h k (by omega)) _ (le_refl _)

lemma Plot.arrangement (p : Plot X Y L) (W : Row ι ℝ) :
    L.res W=0 ↔ Chords.Placed X Y W := by
  rw [L.by_column]
  constructor
  · intro h
    choose P Q g using fun i => p.xGood.join p.yGood (h i) p.free
    exact ⟨P,Q,fun i j => by
      funext k
      simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,g k i j]
      ring⟩
  rintro ⟨A,B,v⟩ k
  apply p.xGood.both p.yGood (p:=A k) (r:=B k)
  intro i j
  have w := congrFun (v i j) k
  simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at w
  rw [w]
  ring

lemma arrow_scaled (x : V ℝ) (d m : ℝ) :
    (m*(len (d • x))⁻¹^3) • (d • x) = (m*|d|⁻¹^3*d) • Chords.arrow x := by
  simp only [Chords.arrow,scaled_len,mul_inv_rev,mul_pow,smul_smul]
  congr 1
  ring

lemma Plot.acceleration (p : Plot X Y L) (w : L.res W=0) (m : ι→ℝ) :
    ∃ f : ℝ→V ℝ,∀ i,force m W i=∑ s∈dirs X Y,slice m X Y s i • f s := by
  obtain ⟨A,B,v⟩ := (p.arrangement W).mp w
  refine ⟨fun s => Chords.arrow (A+s • B),fun i => ?_⟩
  simp only [force,slice,mean,Finset.sum_smul]
  rw [Finset.sum_comm (s:=dirs X Y)]
  apply sum_congr rfl
  intro j _
  by_cases b : i=j
  · simp [b,pull]
  rw [Finset.sum_eq_single_of_mem _ (dir_mem X Y b)]
  · have e : W j-W i=(X j-X i) • (A+rel X Y i j • B) := by
      rw [v,quotient (A:=Y) p.sep i j,smul_add,smul_smul,mul_comm]
    simp only [e,arrow_scaled,pull,ite_true,mul_one]
  intro s _ b'
  simp [Ne.symm b']

lemma Lower.invariant (h : Lower m X Y L (dirs X Y).card) (p : Plot X Y L)
    (w : L.res W=0) : L.res (force m W)=0 := by
  obtain ⟨f,g⟩ := p.acceleration w m
  rw [L.by_column]
  intro k
  simp only [g,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact Grid.collection h.chord (fun s => f s k)

end Strait
