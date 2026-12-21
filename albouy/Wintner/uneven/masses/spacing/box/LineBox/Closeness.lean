module

public import LineBox.Roots

@[expose] public section
noncomputable section
namespace LineBox
open LineGuard LineSeries LinePath Four Set Filter Topology
open scoped Matrix Classical
open LineCensus (radial defect radial_pos radial_neg draw)
variable {μ : Vec Ball} {m Y : Vec ℝ} {z : Vec ℤ} {r : ℕ}

def directedPull (μ : Vec Ball) (z : Vec ℤ) (i j : Label) :=
  if i=j then 0 else
  let term:=μ j/square (exact (z j)-exact (z i))
  if i<j then term else -term

def attempt (μ : Vec Ball) (z : Vec ℤ) (i : Label) :=
  exact (z i)+plus4 (directedPull μ z i)

def within (p : Ball) (r : ℕ) := p.ok && decide (|p.c| + p.r ≤ (r:ℤ))

lemma term_covers (a : Matches μ m) (s : StrictMono z) (i j : Label) :
    Covers (directedPull μ z i j) (m j * radial (value (z j)-value (z i))) := by
  have c : Covers (μ j/square (exact (z j)-exact (z i)))
      (m j/(value (z j)-value (z i))^2) :=
    (a j).div ((Covers.cut _).sub (Covers.cut _)).sq
  rcases lt_trichotomy i j with lt|eq|gt
  · rw [directedPull,ite_eq_right lt.ne,ite_eq_left lt,
      radial_pos (sub_pos.mpr (value_increasing (s lt))),mul_one_div]
    exact c
  · subst j
    rw [directedPull,ite_eq_left rfl,sub_self,radial,zero_div,mul_zero]
    exact Covers.zero
  · rw [directedPull,ite_eq_right gt.ne',ite_eq_right gt.not_gt,
      ←neg_sub (value (z i)) (value (z j)),radial_neg,
      radial_pos (sub_pos.mpr (value_increasing (s gt))),mul_neg,mul_one_div,sub_sq_comm]
    exact c.opp

lemma error_covers (a : Matches μ m) (s : StrictMono z) (i : Label) :
    Covers (attempt μ z i) (defect m (value ∘ z) 1 i) := by
  rw [defect,draw,one_mul,add_comm,←plus_univ]
  exact (Covers.cut _).add (relation.four (term_covers a s i))

lemma bound_value {p : Ball} {x : ℝ} (a : Covers p x) (b : within p r=true) :
    |x|≤value r := by
  obtain ⟨u,v⟩:=Bool.and_eq_true_iff.mp b
  have w : |(p.c:ℝ)|+(p.r:ℝ)≤((r:ℤ):ℝ) := by
    exact_mod_cast (of_decide_eq_true v : |p.c| + p.r ≤ (r:ℤ))
  apply (le_div_iff₀ kpos).2
  rw [mul_comm,←abs_of_pos kpos,←abs_mul]
  calc
    |K*x| = |p.c+(K*x-p.c)| := by rw [add_sub_cancel]
    _ ≤ |(p.c:ℝ)|+|K*x-p.c| := abs_add_le ..
    _ ≤ _ := (add_le_add le_rfl (a u)).trans w

lemma from_error {c : ℤ} {x : ℝ} (v : |x-value c| ≤ value r) :
    Covers (window c r) x := by
  intro _
  change |K*x-↑c|≤((r:ℤ):ℝ)
  rw [show K*x-↑c=K*(x-value c) by unfold value;field_simp [kpos.ne'],
    abs_mul,abs_of_pos kpos]
  rw [mul_comm]
  exact (le_div_iff₀ kpos).mp v

lemma site_bound (p : ∀ i,0<m i) (v : Normal m Y) (a : Matches μ m)
    (s : StrictMono z) (b : ∀ i, within (attempt μ z i) r=true) :
    Matches (fun i=>window (z i) r) Y :=
  fun i=>from_error (close p v (value_increasing.comp s)
    (fun j=>bound_value (error_covers a s j) (b j)) i)

end LineBox
