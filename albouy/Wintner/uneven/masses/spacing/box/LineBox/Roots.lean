module

public import LineBox.Diagram

@[expose] public section
noncomputable section
namespace LineBox
open LineGuard LineSeries LinePath Four Set Filter Topology
open scoped Matrix Classical

def value (c : ℤ) : ℝ := (c:ℝ)/K
def window (c : ℤ) (r : ℕ) : Ball := ⟨c,r,true⟩
def opposite (u v : Ball) := (neg u && pos v) || (pos u && neg v)

def testAt (f : Ball→Ball) (g : Ball→Bool) (c : ℤ) (r : ℕ) :=
  opposite (f (exact (c-r))) (f (exact (c+r))) && g (window c r)

def Separated {n : ℕ} (z : Fin n→ℤ) (r : ℕ) :=
  ∀ i j, i<j → z i+r<z j-r

lemma sign_test {u v : Ball} {x y : ℝ} (a : Covers u x) (b : Covers v y)
    (h : opposite u v=true) : x*y<0 := by
  simp only [opposite,Bool.or_eq_true,Bool.and_eq_true] at h
  rcases h with h|h
  · exact mul_neg_of_neg_of_pos (a.negative h.1) (b.positive h.2)
  · exact mul_neg_of_pos_of_neg (a.positive h.1) (b.negative h.2)

lemma value_increasing : StrictMono value := by
  intro a b h
  exact (div_lt_div_iff_of_pos_right kpos).2 (Int.cast_lt.mpr h)

lemma encloses {c : ℤ} {r : ℕ} {t : ℝ}
    (h : t ∈ Icc (value (c-r)) (value (c+r))) : Covers (window c r) t := by
  have lo := (div_le_iff₀ kpos).mp h.1
  have hi := (le_div_iff₀ kpos).mp h.2
  rw [Int.cast_sub,Int.cast_natCast,mul_comm t] at lo
  rw [Int.cast_add,Int.cast_natCast,mul_comm t] at hi
  intro _
  change |K*t-(c:ℝ)|≤((r:ℤ):ℝ)
  rw [Int.cast_natCast]
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma roots {f : Ball→Ball} {g : Ball→Bool} {F : ℝ→ℝ} {G : ℝ→Prop}
    {n r : ℕ} {z : Fin n→ℤ} (a : Maps f F)
    (b : ∀ {p t}, Covers p t → g p=true → G t) (s : Separated z r)
    (h : ∀ i, testAt f g (z i) r=true) : Crossing n F G := by
  refine ⟨fun i=>value (z i-r),fun i=>value (z i+r),?_,
    fun i j ij=>value_increasing (s i j ij)⟩
  intro i
  obtain ⟨u,v⟩:=Bool.and_eq_true_iff.mp (h i)
  exact ⟨value_increasing.monotone (by omega),
    sign_test (a (Covers.cut _)) (a (Covers.cut _)) u,
    fun _ ht=>b (encloses ht) v⟩

structure Passes (d : Diagram) (r s : ℕ) (a : Fin 2→ℤ) (b : Fin 3→ℤ) : Prop where
  ends : d.ends=true
  separatedA : Separated a r
  separatedB : Separated b s
  half : ∀ i, testAt d.P d.half (a i) r=true
  flat : ∀ i, testAt d.G d.flat (b i) s=true

theorem Passes.sound {d : Diagram} {r s : ℕ} {a : Fin 2→ℤ} {b : Fin 3→ℤ}
    {m : Vec ℝ} {x y l : ℝ} (h : Passes d r s a b) (e : Describes d m x y l) :
    Pass m x y l :=
  ⟨(e.ends h.ends).1,(e.ends h.ends).2,roots e.first e.half h.separatedA h.half,
    roots e.third e.flat h.separatedB h.flat⟩

end LineBox
