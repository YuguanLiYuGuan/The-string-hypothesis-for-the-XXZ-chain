import XXZ.PhaseThreeDimensionAvoid

/-! Step 61, §§4.1–4.2. No need to take a union over a family of
unknown exceptional loci parametrized by the limits. -/
noncomputable section
open Polynomial Complex Finset
namespace XXZ.Step61.Dimension
open Step37 FcWronskian Step60.Fusion Orbit
variable {m d n k : ℕ} {R P f : ℂ[X]}
local notation "ev" => MvPolynomial.eval

def Admissible (k : ℕ) (f : ℂ[X]) :=
  (∀ a : ℂ, ¬(X-C a)^2 ∣ f) ∧
    ∀ r ≤ k, ev (Limit.segment k k r (low k f)) (Auxiliary.badCenter k r) ≠ 0

theorem good_low (k : ℕ) :
    ∃ b : Limit.Polys k, b ≠ 0 ∧ ∀ f : ℂ[X], f.Monic → f.natDegree = 2*k →
      ev (low k f) b ≠ 0 → Admissible k f := by
  obtain ⟨q,hq,h⟩ := no_multiple k
  obtain ⟨p,hp,g⟩ := Limit.all_principal
    (fun (r : Fin (k+1)) (x : Limit.Point k) =>
      ev (Limit.segment k k r.val x) (Auxiliary.badCenter k r.val) ≠ 0)
    (fun r => Limit.segment_good le_rfl (Nat.le_of_lt_succ r.isLt)
      (Auxiliary.center_restriction (Nat.le_of_lt_succ r.isLt)).1)
  refine ⟨q*p,mul_ne_zero hq hp,fun f hf hd he => ?_⟩
  rw [map_mul,mul_ne_zero_iff] at he
  have ht := h _ he.1
  rw [low_eq hf hd] at ht
  exact ⟨ht,fun r hr => g _ he.2 ⟨r,by omega⟩⟩

theorem choose_good (hm : 0 < m) (hd : d.Coprime m)
    {p : Limit.Polys n} (hp : p ≠ 0) :
    ∃ y : Limit.Point n, ev y p ≠ 0 ∧
    ∀ (k : ℕ) (R f : ℂ[X]), R.Monic → R.natDegree+k*m=n → f.Monic → f.natDegree=2*k →
      TraceAt m d (Limit.monicValue 0 (2*n) y) R f → Admissible k f := by
  choose b hb hc using good_low
  obtain ⟨y,he,hg⟩ := choose_source hm hd hp b hb
  exact ⟨y,he,fun k R f hr hn hf hd ht => hc k f hf hd (hg k R f hr hn hf hd ht)⟩

theorem all_limits (hm : 2 ≤ m) (hd : d.Coprime m)
    {p : Limit.Polys n} (hp : p ≠ 0) :
    ∃ y : Limit.Point n, ev y p ≠ 0 ∧
    ∀ (D r : ℕ) (a : ℂ) (Q T : ℂ[X]), D+r*m = n →
      AtAngle D m d r a (Limit.monicValue 0 (2*n) y) Q T →
      ∃ R B V : ℂ[X], R.Monic ∧ B.Monic ∧ NoOrbit (orbitLambda m d) R ∧
        Q = R * B.comp (orbitLambda m d) ∧ T = R * V.comp (orbitLambda m d) ∧
        D = R.natDegree+B.natDegree*m ∧ IsCoprime B V ∧
        Admissible (B.natDegree+r) (rhs d a B V) := by
  obtain ⟨y,he,hy⟩ := choose_good (by omega : 0 < m) hd hp
  refine ⟨y,he,?_⟩
  intro D r a Q T hn h
  obtain ⟨R,B,V,hr,hb,hno,hQ,hT,hD,_,_,ht,hf,hdeg,_⟩ := h.factorization hm hd
  have had := hy _ _ _ hr (by rw [add_mul,← add_assoc,← hD,hn]) hf hdeg ht
  exact ⟨R,B,V,hr,hb,hno,hQ,hT,hD,coprime_of_rhs had.1,had⟩

end XXZ.Step61.Dimension

