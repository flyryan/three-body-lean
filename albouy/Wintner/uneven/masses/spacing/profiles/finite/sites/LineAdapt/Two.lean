module

public import LineAdapt.Scale

@[expose] public section
namespace LineAdapt
noncomputable section
open scoped Matrix Classical
open LineJet LineRibbon LineRecast LineFold


open Four (Label)
open LineGuard EqualStep

variable {G : LineChart.Frame} {m : Label→ℝ} {l a p g t δ : ℝ}

lemma reciprocal (k : t≠0) :
    arm true t⁻¹=t⁻¹ • arm false t := by
  funext i
  rcases LinePencil.labels i with rfl|rfl|rfl|rfl <;>
    simp [LineFold.arm,shape,Pi.smul_apply,smul_eq_mul,k]

theorem horizontal (n : Chart G) (h : Balanced m G.u G.v l) (q : l≠0)
    (f : Family m G.u G.v l a 0 1 t p g)
    (e : bend G.X (arm false t) (gravity m G.X)≠0) : False := by
  obtain ⟨w,v⟩:=G.recover h
  let S : Site:=⟨G,m,l,false,t⟩
  have u : S.From a 1 p g := by
    unfold Site.From
    rw [one_mul,one_mul]
    exact f
  refine orientation n (Site.rays (S:=S) h u e q v) ?_
  intro k'
  have k : t≠0 := k'
  let T : Site:=⟨G,m,l,true,t⁻¹⟩
  have y : T.From (t⁻¹*a) 1 (t⁻¹*p) (t⁻¹*g) := by
    unfold Site.From
    rw [one_mul,one_mul]
    have c:=f.adjust (inv_ne_zero k)
    rw [mul_one,inv_mul_cancel₀ k] at c
    exact c
  have z : T.active := by
    change bend G.X (arm true t⁻¹) (gravity m G.X)≠0
    rw [reciprocal k,LineGuard.bend,map_smul,bracket_scale₂,bracket_scale₃]
    exact mul_ne_zero (inv_ne_zero k) (mul_ne_zero (inv_ne_zero k) e)
  exact Site.rays (S:=T) h y z q v

theorem vertical (n : Chart G) (h : Balanced m G.u G.v l) (q : l≠0)
    (f : Family m G.u G.v l a 0 0 1 p g)
    (e : bend G.X (arm true 0) (gravity m G.X)≠0) : False := by
  obtain ⟨w,v⟩:=G.recover h
  let S : Site:=⟨G,m,l,true,0⟩
  have u : S.From a 1 p g := by
    unfold Site.From
    rw [one_mul,one_mul]
    exact f
  obtain ⟨A,c,r⟩:=n
  exact LineFold.exclude r (Site.rays (S:=S) h u e q v) (Over.zero (A:=A))

theorem impossible (n : Chart G) (h : Balanced m G.u G.v l) (q : l≠0)
    (f : Family m G.u G.v l a 0 δ t p g)
    (e : let E:=LineZero.point δ t
         bend G.X (shape E.1 E.2) (gravity m G.X)≠0) : False := by
  have y:=f.adjust (inv_ne_zero (LineZero.unit_ne f.depth))
  simp only [inv_mul_eq_div] at y
  by_cases k:δ=0
  · subst δ
    have j:=f.depth.resolve_left (not_not.mpr rfl)
    simp only [LineZero.point,LineZero.unit,ite_true,zero_div,div_self j] at y e
    exact vertical n h q y e
  simp only [LineZero.point,LineZero.unit,k,ite_false,div_self k] at y e
  exact horizontal n h q y e

end

end LineAdapt
