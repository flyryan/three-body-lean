module

public import LineFold.Slide

@[expose] public section
namespace LineFold
noncomputable section
open scoped Matrix Classical
open LineJet LineRibbon LineRecast LineGuard LineSeries


open Four (Label)
open LineChart (List4 Frame)

def arm (b : Bool) (t : ℝ) := EqualStep.shape (if b then t else 1) (if b then 1 else t)
def side (b : Bool) := EqualStep.shape (if b then -1 else 0) (if b then 0 else 1)

variable (G : Frame) (b : Bool) (t : ℝ) (m : List4 ℝ)

lemma weight (i j : Label) :
    (if i<j then m j*((G.X j-G.X i)⁻¹*(G.X j-G.X i)⁻¹)
      else 0-m j*((G.X j-G.X i)⁻¹*(G.X j-G.X i)⁻¹)) =
    Strait.pull m G.X i j := by
  have k := (G.seed 0 0).separate
  change StrictMono G.X at k
  unfold Strait.pull
  rcases lt_trichotomy i j with a|a|a
  · have h:=sub_pos.mpr (k a)
    rw [ite_eq_left a,abs_of_pos h]
    have u:=h.ne'
    field_simp
  · subst j
    simp
  · have h:=sub_neg.mpr (k a)
    rw [ite_eq_right (not_lt.mpr a.le),abs_of_neg h]
    have u:=h.ne
    field_simp
    ring

lemma direct (i j : ℕ) :
    (scene G b t m).net i j =
      Strait.mean m G.X (fun k l=>
        Beam.rel G.X (arm b t) k l ^ i * Beam.rel G.X (side b) k l ^ j) := by
  funext k
  have a (l : Label) : (scene G b t m).edge i j k l =
      Strait.pull m G.X k l *
        (Beam.rel G.X (arm b t) k l ^ i * Beam.rel G.X (side b) k l ^ j) := by
    rw [←weight]
    simp only [Diagram.edge,Diagram.rel,scene,arm,side,EqualStep.shape,Beam.rel,
      div_eq_mul_inv,times_eq]
  rw [Diagram.net,a,a,a,a,Strait.mean]
  simp only [Label,Fin.sum_univ_four]

lemma third (l : ℝ) (i : ℕ) :
    ((scene G b t m).start l).raw i 0 .third =
      (if b then t else 1)*G.high (Strait.moment m G.X (arm b t) i)-
      (if b then 1 else t)*G.low (Strait.moment m G.X (arm b t) i) := by
  simp only [Diagram.start,direct,pow_zero,mul_one]
  simp only [Diagram.project,LineJet.triple,Diagram.mid,Diagram.far,Diagram.lead,scene,
    Frame.low,Frame.high,LineBasis.Axes.rest,LineBasis.Axes.lead,Strait.moment,div_eq_mul_inv]
  ring

lemma raw_linear (i : ℕ) (r s : ℝ) :
    (draft G b t r s).raw i 0 .third =
    r*((scene G b t G.B).start 0).raw i 0 .third+
    s*((scene G b t G.C).start 1).raw i 0 .third := by
  unfold draft
  have a : blend G r s=(fun j=>r*G.B j+s*G.C j) := by
    funext j;unfold blend;ring
  rw [a,third,third,third]
  simp only [Strait.moment,Frame.mean_linear,Frame.low,Frame.high,LineBasis.Axes.rest,
    LineBasis.Axes.lead]
  ring

theorem stable_all (h : ℝ) : stable G b t h := by
  intro i
  simp only [polar,Start.P,raw_linear]
  ring

end

end LineFold
