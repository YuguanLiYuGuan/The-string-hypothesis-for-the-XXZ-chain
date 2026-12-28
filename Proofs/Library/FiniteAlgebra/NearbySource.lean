import XXZ.PhaseThreeNearby

/-! One source for all of (5), (10) and the separated orbits of (1).
Only countably many nearby parameters have to be kept. -/
noncomputable section
open Polynomial Complex
namespace XXZ.Step61.Nearby
open Step37 FcWronskian Step60.Fusion Orbit Auxiliary
variable {m d n : ℕ}
local notation "ev" => MvPolynomial.eval

def Source (m d : ℕ) (η : ℕ → ℂ) (F : ℕ → Limit.Eqns n) (y : Limit.Point n) : Prop :=
  (∀ i, Limit.Good m (fun _ => cosh (η i)) F y) ∧
  (∀ k ≤ n/m, ∀ x : Limit.Solutions (F k) y,
    Limit.Admissible (orbitLambda m d) k m x.val) ∧
  ∀ (k : ℕ) (R f : ℂ[X]), R.Monic → R.natDegree+k*m=n → f.Monic → f.natDegree=2*k →
    TraceAt m d (Limit.monicValue 0 (2*n) y) R f → Dimension.Admissible k f

theorem source (hm : 2 ≤ m) (hd : d.Coprime m)
    (η : ℕ → ℂ) (hη : ∀ i, 0 < (η i).re) (F : ℕ → Limit.Eqns n) :
    ∃ y : Limit.Point n, Source m d η F y := by
  have hp : 0 < m := by omega
  obtain ⟨hz,hD⟩ := lambda_lead hp d
  obtain ⟨p,hp₁,hp₂⟩ := Limit.general_admissible_all n hm _ hz hD F
  choose q hq hq' using fun i => Limit.good_generic hp (fun _ => cosh (η i))
    (fun _ _ => outside (hη i)) F
  choose b hb hb' using Dimension.good_low
  obtain ⟨y,hy,hg⟩ := Dimension.choose_many hp hd (p:=fun i => p*q i)
    (fun i => mul_ne_zero hp₁ (hq i)) b hb
  simp only [map_mul,mul_ne_zero_iff] at hy
  refine ⟨y,fun i => hq' i y (hy i).2,hp₂ y (hy 0).1,?_⟩
  intro k R f hr hn hf hf' ht
  exact hb' k f hf hf' (hg k R f hr hn hf hf' ht)

end XXZ.Step61.Nearby

