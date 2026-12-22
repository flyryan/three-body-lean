module

public import LineHorizon.Barrier
public import LineMirror.Spacings
public import LineCensus.Range

@[expose] public section
namespace LineHorizon
noncomputable section
open scoped Matrix Classical
open Four Tilt Horizon Beam LineGuard LineCurve RealPatch Set Filter MvPolynomial

open LineCensus
variable {m : Label → ℝ} {a b G : ℝ} {p : Eqn}

/-- The independent variable is the ratio of the middle gap to either
outer gap. Its unit value corresponds to three equal gaps. -/
def ratio : Eqn →ₐ[ℤ] Polynomial ℤ :=
  aeval ![2+Polynomial.X,4+2*Polynomial.X]

lemma evaluate (p : Eqn) (x : ℝ) :
    Polynomial.aeval x (ratio p)=aeval ![2+x,4+2*x] p := by
  induction p using MvPolynomial.induction_on with
  | C n =>
    rw [ratio,aeval_C,aeval_C]
    simp only [AlgHom.commutes]
  | add _ _ hp hq => rw [map_add,map_add,hp,hq,map_add]
  | mul_X p i hp =>
    rw [map_mul,map_mul,hp,map_mul,aeval_X]
    fin_cases i <;> simp [ratio,map_ofNat]

lemma one (s : Safe p) : Polynomial.aeval (1:ℝ) (ratio p)≠0 := by
  rw [evaluate,show (2:ℝ)+1=3 by norm_num,show (4:ℝ)+2*1=6 by norm_num]
  exact s.at36

lemma needed (h : Restricts p) (g : 0<G) (r : Allows G m a b a)
    (n : ¬PairedOrder m) : Polynomial.aeval (b/a) (ratio p)=0 := by
  have t : OptionAt m a b a:=⟨G,g,r⟩
  obtain ⟨x,y,_⟩:=t.positive
  obtain ⟨I,q,w,U,z,s,f,k,l,_,_,i,j,d⟩:=r
  let u:=2+2*(b/a)
  have o : InOrder U u (u+2) := by
    intro r
    rw [l r 0,l 1 0,i,smul_smul]
    congr 1
    fin_cases r <;> norm_num [LineGuard.sites,u] <;> first | linarith | field_simp; linarith
  have v : 2<u:=lt_add_of_pos_right _ (by positivity)
  have a₁ : (u+2)/2=2+b/a:=by unfold u;ring
  have a₂ : u+2=4+2*(b/a):=by unfold u;ring
  rw [evaluate,←a₁,←a₂]
  apply h v s o f k
  rintro ⟨r₀,r₁⟩
  exact n ⟨mul_left_cancel₀ g.ne' r₀,mul_left_cancel₀ g.ne' r₁⟩

def Classifies (P : Polynomial ℤ) :=
  ∀ {m : Label→ℝ} {a b : ℝ}, (∀ i,0<m i) → 0<a → 0<b →
    Polynomial.aeval (b/a) P≠0 →
      (OptionAt m a b a ↔ PairedOrder m) ∧ ∀ G:ℝ,0<G → (Allows G m a b a ↔ PairedOrder m)

lemma classifies (h : Restricts p) : Classifies (ratio p) := by
  intro m a b r x y e
  have t (G : ℝ) (g : 0<G) : Allows G m a b a ↔ PairedOrder m :=
    ⟨fun f=>Classical.byContradiction fun c=>e (needed h g f c),fun w=>allows g r w x y⟩
  refine ⟨⟨?_,fun w=>⟨1,one_pos,(t 1 one_pos).mpr w⟩⟩,t⟩
  rintro ⟨G,g,f⟩
  exact (t G g).mp f

theorem criterion : ∃ P : Polynomial ℤ, Polynomial.aeval (1:ℝ) P≠0 ∧ Classifies P := by
  obtain ⟨p,s,h⟩:=LineHorizon.barrier
  exact ⟨ratio p,one s,classifies h⟩

end

end LineHorizon
