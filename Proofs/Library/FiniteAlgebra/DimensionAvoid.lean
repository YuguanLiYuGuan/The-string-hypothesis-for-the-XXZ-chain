import XXZ.PhaseThreeDimensionSource
import XXZ.PhaseThreeAvoidFactors
import XXZ.PhaseThreeOrbitFinal

/-! Step 61 §4.1. A simultaneous choice of the source for all limits in
(10). We can impose an additional nonempty principal open in the source
space. Square-freeness is needed before, and not only after, introducing
the normal coordinates. -/
noncomputable section
open Polynomial Complex Finset
namespace XXZ.Step61.Dimension
open Step37 FcWronskian Step60.Fusion Orbit
variable {m d n k : ℕ} {R P f : ℂ[X]} {K : Subfield ℂ}
local notation "ev" => MvPolynomial.eval

theorem avoid {ι : Type} {x : ι → ℂ} (hx : AlgebraicIndependent K x)
    {p : MvPolynomial ι ℂ} (hp : p ≠ 0) (hK : (p.coeffs : Set ℂ) ⊆ K) :
    ev x p ≠ 0 := by
  have h : p ∈ Set.range (MvPolynomial.map (σ:=ι) (algebraMap K ℂ)) :=
    MvPolynomial.mem_range_map_iff_coeffs_subset.mpr fun z hz => ⟨⟨z,hK hz⟩,rfl⟩
  obtain ⟨q,rfl⟩ := h
  intro he
  rw [←MvPolynomial.eval₂_eq_eval_map,←MvPolynomial.aeval_def] at he
  exact hp ((congrArg _ ((algebraicIndependent_iff.mp hx) q he)).trans (map_zero _))

def low (k : ℕ) (P : ℂ[X]) : Limit.Point k := fun i => P.coeff i.val

theorem low_eq (h : f.Monic) (hd : f.natDegree = 2*k) :
    Limit.monicValue 0 (2*k) (low k f) = f := by
  ext i
  rw [Limit.monic_coeff]
  rcases lt_trichotomy i (2*k) with hi|rfl|hi
  · simp [Limit.monicVar,Limit.variableAt,hi,low]
  · simp [Limit.monicVar,←hd,h.coeff_natDegree]
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    simp [Limit.monicVar,not_lt.mpr hi.le,hi.ne']

theorem choose_many (hm : 0 < m) (hd : d.Coprime m)
    {p : ℕ → Limit.Polys n} (hp : ∀ i, p i ≠ 0) (b : ∀ k : ℕ, Limit.Polys k)
    (hb : ∀ k, b k ≠ 0) :
    ∃ y : Limit.Point n, (∀ i, ev y (p i) ≠ 0) ∧
    ∀ (k : ℕ) (R f : ℂ[X]), R.Monic → R.natDegree+k*m=n → f.Monic → f.natDegree=2*k →
      TraceAt m d (Limit.monicValue 0 (2*n) y) R f → ev (low k f) (b k) ≠ 0 := by
  obtain ⟨U,hu,hi⟩ := exists_probes hm d
  let A := (⋃ i, ((p i).coeffs : Set ℂ)) ∪ (⋃ k : ℕ, ((b k).coeffs : Set ℂ))
  have ha : A.Countable := (Set.countable_iUnion fun i => (p i).coeffs.countable_toSet).union
    (Set.countable_iUnion fun i => (b i).coeffs.countable_toSet)
  let K := Subfield.closure (coefficients m d U ∪ A)
  let : Countable K := countable_ground ((countable_coefficients _ _ _).union ha)
  have hA : A ⊆ K := Set.Subset.trans Set.subset_union_right Subfield.subset_closure
  obtain ⟨y,hy⟩ := independent_point K (2*n)
  refine ⟨y,fun i => avoid hy (hp i) (fun z hz => hA (.inl (Set.mem_iUnion.mpr ⟨i,hz⟩))),?_⟩
  intro k R f hR hn hf hdeg hs
  have hfi : AlgebraicIndependent K (low k f) := by
    by_cases hk : 0 < k
    · exact trace_independent hm hd hk hR hn hf hdeg
        (U:=U) (Set.Subset.trans Set.subset_union_left Subfield.subset_closure)
        hu hi hy hs
    have he : k = 0 := by omega
    subst k
    let : IsEmpty (Limit.Id 0) := ⟨fun i => Nat.not_lt_zero _ i.isLt⟩
    exact algebraicIndependent_empty_type_iff.mpr (algebraMap K ℂ).injective
  exact avoid hfi (hb k) (fun z hz => hA (.inr (Set.mem_iUnion.mpr ⟨k,hz⟩)))

theorem choose_source (hm : 0 < m) (hd : d.Coprime m)
    {p : Limit.Polys n} (hp : p ≠ 0) (b : ∀ k : ℕ, Limit.Polys k)
    (hb : ∀ k, b k ≠ 0) :
    ∃ y : Limit.Point n, ev y p ≠ 0 ∧
    ∀ (k : ℕ) (R f : ℂ[X]), R.Monic → R.natDegree+k*m=n → f.Monic → f.natDegree=2*k →
      TraceAt m d (Limit.monicValue 0 (2*n) y) R f → ev (low k f) (b k) ≠ 0 := by
  obtain ⟨y,h,g⟩ := choose_many hm hd (p:=fun _ => p) (fun _ => hp) b hb
  exact ⟨y,h 0,g⟩

theorem no_multiple (k : ℕ) :
    ∃ b : Limit.Polys k, b ≠ 0 ∧ ∀ x : Limit.Point k, ev x b ≠ 0 →
      ∀ a : ℂ, ¬(X-C a)^2 ∣ Limit.monicValue 0 (2*k) x := by
  exact Limit.generic_avoid (by omega : 0+2*k ≤ 2*k) (le_refl 2)
    (fun a => (X-C a)^2) (fun a => (monic_X_sub_C a).pow 2)
    (fun a => by rw [natDegree_pow,natDegree_X_sub_C,mul_one])
    (fun i => (X-C (MvPolynomial.X 0))^2) (by intro i y; simp)

theorem coprime_of_rhs {B V : ℂ[X]} {a : ℂ}
    (hf : ∀ c : ℂ, ¬(X-C c)^2 ∣ rhs d a B V) : IsCoprime B V := by
  classical
  rw [←EuclideanDomain.gcd_isUnit_iff,isUnit_iff_degree_eq_zero]
  by_contra hne
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_root _ hne
  have hd := dvd_iff_isRoot.mpr hu
  obtain ⟨p,hp⟩ := dvd_trans hd (EuclideanDomain.gcd_dvd_left B V)
  obtain ⟨v,hv⟩ := dvd_trans hd (EuclideanDomain.gcd_dvd_right B V)
  refine hf u ⟨rhs d a p v,?_⟩
  rw [hp,hv]
  unfold rhs wronskian
  rw [derivative_mul,derivative_mul]
  ring

end XXZ.Step61.Dimension

