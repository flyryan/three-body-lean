module

public import LineAdapt.Affine

@[expose] public section
namespace LineAdapt
noncomputable section
open scoped Matrix Classical
open LineJet LineRibbon LineRecast LineFold


/-- Express a monomial of the new slopes as a test of the old ones.
The four indices count the two new and then the two old powers. -/
def term (w : Switch) (i j r s : ℕ) : Test :=
  fun x y=>w.first x ^ i*w.second x y ^ j*x^r*y^s

def shear (b : Bench ℝ) : Switch := ⟨b.pitch,b.alpha,b.V⟩

def gain (b : Bench ℝ) (n : ℕ) : ℝ := if 3≤n then b.gain else 1

def Base (b : Bench ℝ) (s : Data) :=
  ∀ i j c, b.axis i j c=gain b (i+j)*direct s i j c

variable {b : Bench ℝ} {s : Data}

lemma depth (o : b.one=1) (a : Base b s) (c : Slot) {n i j : ℕ} (h : i+j≤n) :
    b.depth n i j c=gain b n*direct s i j c := by
  rw [Bench.depth,a,o]
  unfold gain
  split_ifs <;> first | omega | ring

lemma raise_second (w : Switch) (j r s : ℕ) :
    term w 0 (j+1) r s =
    w.a • term w 0 j r s + w.v • term w 0 j (r+1) s + term w 0 j r (s+1) := by
  funext x y
  simp only [term,Switch.second,pow_succ,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma raise_first (w : Switch) (i j r : ℕ) :
    term w (i+1) j r 0 = w.p • term w i j r 0 + term w i j (r+1) 0 := by
  funext x y
  simp only [term,Switch.first,pow_succ,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma inner (o : b.one=1) (a : Base b s) (c : Slot) (n j r u : ℕ)
    (h : j+r+u≤n) :
    b.inner n c j r u=gain b n*s.obs c (term (shear b) 0 j r u) := by
  induction j generalizing r u with
  | zero =>
    rw [Bench.inner,depth o a c (by omega)]
    unfold term LineRibbon.direct
    simp only [pow_zero,one_mul]
  | succ j ih =>
    rw [Bench.inner,ih r u (by omega),ih (r+1) u (by omega),ih r (u+1) (by omega),
      raise_second,map_add,map_add,map_smul,map_smul]
    simp only [smul_eq_mul,shear]
    ring

lemma outer (o : b.one=1) (a : Base b s) (c : Slot) (n i j r : ℕ)
    (h : i+j+r≤n) :
    b.outer n j c i r=gain b n*s.obs c (term (shear b) i j r 0) := by
  induction i generalizing r with
  | zero =>rw [Bench.outer,inner o a c n j r 0 (by omega)]
  | succ i ih =>
    rw [Bench.outer,ih r (by omega),ih (r+1) (by omega),raise_first,map_add,map_smul]
    simp only [smul_eq_mul,shear]
    ring

lemma output (o : b.one=1) (a : Base b s) :
    b.output=scaled b.gain (direct ((shear b).onData s)) := by
  funext i j c
  let f:Test:=fun x y=>x^i*y^j
  let w:=shear b
  let z:Row ℝ:=fun k=>s.obs k (w.pull f)
  have m : (fun k=>b.outer (i+j) j k i 0)=gain b (i+j) • z := by
    funext k
    rw [outer o a k _ i j 0 (by omega)]
    unfold term
    simp only [pow_zero,mul_one]
    rfl
  rw [Bench.output,m]
  change w.matrix (gain b (i+j) • z) c=if 3≤ i+j then b.gain*w.matrix z c else w.matrix z c
  rw [map_smul,Pi.smul_apply,smul_eq_mul,gain]
  split <;> simp

end

end LineAdapt
