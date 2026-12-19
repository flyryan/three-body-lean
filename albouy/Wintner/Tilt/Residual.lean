module

public import Tilt.Vanishing

/-! Subtract the exact trial profile R = -h² from the ratio equation. -/
@[expose] public section
noncomputable section
namespace Tilt
open Place

variable {F : Type} [Field F] [Algebra ℝ F] {D : Derivation ℤ F F}
  {R w : F} {K : ℝ} {i j k : Edge F}

def excess (D : Derivation ℤ F F) (R : F) (K : ℝ) : F :=
  D (D R) - 8*(R - algebraMap ℝ F K)

theorem Turning.dd (t : Turning D R i) :
    D (D (i.h^2)) = 2*(1+i.h^2)*(1+3*i.h^2) := by
  simp only [_root_.sq,D.leibniz,smul_eq_mul,t.dh,map_neg,map_add,D.map_one_eq_zero]
  ring

theorem Turning.correct (t : Turning D R i) (K : ℝ) :
    i.h * excess D (R+i.h^2) (K-1) - 3 * D (R+i.h^2)*(1-i.h^2) =
      i.h * excess D R K - 3*D R*(1-i.h^2) := by
  unfold excess
  rw [map_sub,map_one,map_add,map_add,t.dd,_root_.sq i.h,D.leibniz,smul_eq_mul,t.dh]
  ring

theorem Motion.residual (s : Motion D R w K i j k) :
    i.a * (i.h * excess D (R+i.h^2) (K-1) - 3 * D (R+i.h^2)*(1-i.h^2)) =
      3*D R*((j.a+k.a)-(j.b+k.b)) - (j.c+k.c)*excess D R K := by
  rw [s.first.correct]
  have e := s.law.ratio
  rw [s.first.bh,s.first.ch] at e
  unfold excess
  linear_combination e

theorem Motion.residue_zero (s : Motion D R w K i j k) {P : Place F}
    (g : Ground P) {x h : P.k} (v : Vanishing P i x h)
    (p : Clean P j) (q : Clean P k) (t : P.Tangent D) : h = 0 := by
  have hv := v.contact s.first
  have dz := t.stable hv
  have ev : P.At (excess D (R+i.h^2) (K-1)) 0 (8*(g.real K-1)) := by
    unfold excess
    exact ((t.stable dz).sub (hv.sub (g.lift (K-1))).eight).change (by
      rw [map_sub,map_one]
      ring)
  obtain ⟨n,d,hd,hn,nd⟩ := v.zero.posLead s.first.nz
  obtain ⟨u,hu,nu⟩ := v.lead s.first g hd nd
  have lhs := hu.mul0 ((v.slope.smul ev).sub
    (dz.three.smul (P.one.sub (v.slope.pow0 2))))
  have pj := p.quiet g (n:=-3*n) (by omega)
  have qk := q.quiet g (n:=-3*n) (by omega)
  obtain ⟨b,db⟩ := t.reg (v.shape s.first)
  obtain ⟨b',ddb⟩ := t.reg db
  have e := lhs.eq ((db.three.smul ((pj.a.add qk.a).sub (pj.b.add qk.b))).sub
    ((pj.c.add qk.c).mul0 (ddb.sub ((v.shape s.first).sub (g.lift K)).eight))) s.residual
  simpa [nu, sub_ne_zero.mpr (g.high s.law)] using e

theorem Vanishing.tangent_single {P : Place F}
    (t : P.Tangent D) (g : Ground P) {x h : P.k} (v : Vanishing P i x h)
    (f : Turning D R i) (j₀ : Turning D R j) (p : Pair i j) : Clean P j := by
  rcases v.other f p j₀ g with c|⟨y,e⟩
  · exact c
  have a := (e.slope.add v.slope).change (neg_add_cancel h)
  have b := t.stable a
  rw [map_add] at b
  have he := ((e.dh j₀).add (v.dh f)).unique b
  exfalso
  apply v.nf f g
  linear_combination (-1/2)*he

theorem Motion.transverse {P : Place F} (s : Motion D R w K i j k) (g : Ground P)
    (hd : P.At i.d 0 0) (t : P.Tangent D) : False := by
  obtain ⟨⟨x,ha⟩,⟨y,hb⟩⟩ := s.reg g hd (.inl t)
  have hn := g.nz s.first.pos.ne'
  have nx : x ≠ 0 := by
    intro hz
    have yy := hb.eq (t.stable (ha.change hz)) s.first.dA.symm
    apply hn
    rw [← s.first.norm_at g ha hb,hz,yy]; ring
  have v : Vanishing P i x (y/x) := ⟨ha,nx,hb.div0 ha nx,hd⟩
  have p := v.tangent_single t g s.first s.second s.left
  have q := v.tangent_single t g s.first s.third s.right
  have he := s.residue_zero g v p q t
  have dz := t.stable (v.slope.change he)
  exact v.nf s.first g (neg_eq_zero.mp ((v.dh s.first).unique dz))

end Tilt
