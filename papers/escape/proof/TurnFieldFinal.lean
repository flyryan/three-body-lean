import TurnFieldPair

/-! Exchanging the order of the angular and size coordinates without extending the field. -/
namespace Three.TurnField
noncomputable section
open LogPole LinePole ZPlane LineChart IsoDerivative Polynomial
variable {K E : Type*} [Field K] [Field E] [CharZero K] [CharZero E]
  {φ ψ : (FieldOf K)[X] →+* E} {D Z : E → E} {d δ : FieldOf K → FieldOf K}


structure Board (φ ψ : (FieldOf K)[X] →+* E) (D Z : E → E)
    (δ d : FieldOf K → FieldOf K) : Prop where
  original : LineField.Chart φ D Z δ
  data : IsoDerivative.Scale K δ
  other : Swap ψ D Z d
  first : ψ X = radius φ
  second : ψ (C (coordinate K))=φ X
  scalar_eq : ∀ a,ψ (C (scalar K a))=φ (C (scalar K a))
  fixed : ∀ x,d x=0 → ∃ a:K,x=scalar K a

omit [CharZero E] in
theorem transpose (t : LineField.Chart φ D Z δ) (s : IsoDerivative.Scale K δ) :
    ∃ ψ d, Board φ ψ D Z δ d := by
  obtain ⟨i,ρ,l⟩:=(free t s).exists_pair
  have w : Law (fun _:K=> (0:K)) := by
    constructor <;> intros <;> simp
  obtain ⟨v,W,f⟩:=LineChart.chart w
  let a:=ρ.comp (put (FieldOf K))
  have q (k:FieldOf K):a (C k)=i k:=l.upper k
  have u : a X=radius φ:=l.main
  have j (k:K):i (scalar K k)=φ (C (scalar K k)):=l.lower k
  have r : ∀ x, D (i x)=i (v x) := by
    apply LineChart.unique (t.dx.pre i) (f.dx.post i)
    · change D (i (coordinate K))=i (v (coordinate K))
      rw [l.origin,t.variable.1,coordinate,f.variable.1,map_one]
    intro c
    change D (i (scalar K c))=i (v (scalar K c))
    rw [j,(t.value _).1,scalar,RingHom.comp_apply,(f.value _).1,map_zero]
  have y : ∀ x,Z (i x)=0:=LineChart.fixed t.dy
    (by rw [l.origin,t.variable.2]) (fun c=>by rw [j,(t.value _).2,s.fixed,map_zero,map_zero])
  refine ⟨a,v,t,s,⟨swap_parameter t.toParameter l,t.dx,t.dy,f.dx,?_,?_,?_,?_⟩,
    u,(q _).trans l.origin,fun x=>(q _).trans (j x),fun _ h=>LineField.constant f h⟩
  · rw [u,radius,(t.value _).1]
  · rw [u,radius,(t.value _).2,s.radial]
  · intro c;rw [q,q,r]
  intro c;rw [q,y]

end
end Three.TurnField
