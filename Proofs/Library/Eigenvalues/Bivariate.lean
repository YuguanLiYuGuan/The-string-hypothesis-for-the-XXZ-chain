import Mathlib

/-! Step 36, general part 1. Bivariate polynomials along a root family.

For `q ∈ ℂ[z][E]` we write `ev q z E` for its value, `dz q` for the derivative in `z` and
`derivative q` for the derivative in `E`. If `F` is monic in `E` then `nrm F g` is the polynomial
in `z` whose value is the product of `g(z, ·)` over the roots of `F(z, ·)` with multiplicity
(a resultant). The chain identity at the end is the identity (★) of `axis_route.md`:

  z'(u)^D · P_c(z(u)) = Q(z(u)) · ∏_j (c z'(u) - ρ_j'(u)),

where `Q = nrm F (∂_E G)`, `P_c = nrm F (∂_z G + c ∂_E G)` and `G` vanishes on the roots.
Nothing here refers to the XXZ chain. -/
noncomputable section
open Polynomial Finset
namespace XXZ.Pencil

/-- Value of `q ∈ ℂ[z][E]` at the point `(z, E)`. -/
def ev (q : ℂ[X][X]) (z E : ℂ) : ℂ := (q.map (evalRingHom z)).eval E

/-- Coefficientwise derivative in the inner variable `z`. -/
def dz (q : ℂ[X][X]) : ℂ[X][X] :=
  ∑ k ∈ range (q.natDegree + 1), monomial k (derivative (q.coeff k))

theorem ev_eq_sum (q : ℂ[X][X]) (z E : ℂ) :
    ev q z E = ∑ k ∈ range (q.natDegree + 1), (q.coeff k).eval z * E ^ k := by
  unfold ev
  rw [eval_map, eval₂_eq_sum_range]
  rfl

theorem ev_dz (q : ℂ[X][X]) (z E : ℂ) :
    ev (dz q) z E =
      ∑ k ∈ range (q.natDegree + 1), (derivative (q.coeff k)).eval z * E ^ k := by
  unfold ev dz
  rw [Polynomial.map_sum, eval_finsetSum]
  refine sum_congr rfl fun k _ => ?_
  rw [map_monomial, eval_monomial, coe_evalRingHom]

theorem ev_derivative (q : ℂ[X][X]) (z E : ℂ) :
    ev (derivative q) z E =
      ∑ k ∈ range (q.natDegree + 1), (q.coeff k).eval z * (k * E ^ (k - 1)) := by
  unfold ev
  rw [← derivative_map, derivative_eval,
    sum_over_range' _ (by intro k; simp) (q.natDegree + 1)
      (Nat.lt_succ_of_le natDegree_map_le)]
  refine sum_congr rfl fun k _ => ?_
  rw [coeff_map, coe_evalRingHom]
  ring

@[simp] theorem ev_add (p q : ℂ[X][X]) (z E : ℂ) : ev (p + q) z E = ev p z E + ev q z E := by
  simp [ev]

@[simp] theorem ev_mul (p q : ℂ[X][X]) (z E : ℂ) : ev (p * q) z E = ev p z E * ev q z E := by
  simp [ev]

@[simp] theorem ev_CC (c z E : ℂ) : ev (C (C c)) z E = c := by
  simp [ev]

theorem natDegree_dz_le (q : ℂ[X][X]) : (dz q).natDegree ≤ q.natDegree := by
  unfold dz
  refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  exact (natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp (mem_range.mp hk))

/-- Chain rule along a curve `u ↦ (z u, ρ u)`. The variable `u` may be real or complex. -/
theorem hasDerivAt_ev {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    (q : ℂ[X][X]) {z ρ : 𝕜 → ℂ} {z' ρ' : ℂ} {u : 𝕜}
    (hz : HasDerivAt z z' u) (hρ : HasDerivAt ρ ρ' u) :
    HasDerivAt (fun v => ev q (z v) (ρ v))
      (ev (dz q) (z u) (ρ u) * z' + ev (derivative q) (z u) (ρ u) * ρ') u := by
  have hterm (k : ℕ) : HasDerivAt (fun v => (q.coeff k).eval (z v) * ρ v ^ k)
      ((derivative (q.coeff k)).eval (z u) * z' * ρ u ^ k +
        (q.coeff k).eval (z u) * (k * ρ u ^ (k - 1) * ρ')) u :=
    (((q.coeff k).hasDerivAt (z u)).comp u hz).mul (hρ.fun_pow k)
  have hsum := HasDerivAt.fun_sum (u := range (q.natDegree + 1)) (fun k _ => hterm k)
  have hfun : (fun v => ev q (z v) (ρ v)) =
      fun v => ∑ k ∈ range (q.natDegree + 1), (q.coeff k).eval (z v) * ρ v ^ k := by
    funext v
    exact ev_eq_sum q (z v) (ρ v)
  rw [hfun]
  convert hsum using 1
  rw [ev_dz, ev_derivative, sum_mul, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  ring

/-- The product of `g(z, ·)` over the roots of the monic polynomial `F(z, ·)`, as a polynomial
in `z`. -/
def nrm (F g : ℂ[X][X]) : ℂ[X] := resultant F g F.natDegree F.natDegree

theorem nrm_eval {F g : ℂ[X][X]} (hF : F.Monic) (hg : g.natDegree ≤ F.natDegree) (z : ℂ) :
    (nrm F g).eval z = ((F.map (evalRingHom z)).roots.map fun E => ev g z E).prod := by
  have h := resultant_map_map F g F.natDegree F.natDegree (evalRingHom z)
  have hd : (F.map (evalRingHom z)).natDegree = F.natDegree := hF.natDegree_map _
  have hp := resultant_eq_prod_eval (F.map (evalRingHom z)) (g.map (evalRingHom z))
    F.natDegree (natDegree_map_le.trans hg) (IsAlgClosed.splits _)
  rw [hd] at hp
  unfold nrm
  rw [← coe_evalRingHom, ← h, hp, (hF.map _).leadingCoeff, one_pow, one_mul]
  rfl

/-- `nrm` along a family of roots that lists all roots with multiplicity. -/
theorem nrm_eval_family {ι : Type*} [Fintype ι] {F g : ℂ[X][X]} (hF : F.Monic)
    (hg : g.natDegree ≤ F.natDegree) {z : ℂ} {ρ : ι → ℂ}
    (h : F.map (evalRingHom z) = ∏ i, (X - C (ρ i))) :
    (nrm F g).eval z = ∏ i, ev g z (ρ i) := by
  have hr : (F.map (evalRingHom z)).roots = (univ : Finset ι).val.map ρ := by
    have e : Multiset.map (fun i => X - C (ρ i)) (univ : Finset ι).val =
        (Multiset.map ρ (univ : Finset ι).val).map (fun a => X - C a) := by
      rw [Multiset.map_map]
      rfl
    rw [h, Finset.prod_eq_multiset_prod, e, roots_multiset_prod_X_sub_C]
  rw [nrm_eval hF hg, hr, Multiset.map_map, Finset.prod_eq_multiset_prod]
  rfl

/-- A root of `F(z, ·)` in the family. -/
theorem ev_root_of_family {ι : Type*} [Fintype ι] {F : ℂ[X][X]} {z : ℂ} {ρ : ι → ℂ}
    (h : F.map (evalRingHom z) = ∏ i, (X - C (ρ i))) (i : ι) : ev F z (ρ i) = 0 := by
  unfold ev
  rw [h, eval_prod]
  exact Finset.prod_eq_zero (mem_univ i) (by simp)

/-- The numerator `P_c` and the denominator `Q` of the slope function. -/
def slopeDen (F G : ℂ[X][X]) : ℂ[X] := nrm F (derivative G)
def slopeNum (F G : ℂ[X][X]) (c : ℂ) : ℂ[X] := nrm F (dz G + C (C c) * derivative G)

/-- One branch: if `G` vanishes along the curve, the two partial derivatives are tied. -/
theorem branch_identity {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    (G : ℂ[X][X]) (c : ℂ) {z ρ : 𝕜 → ℂ} {z' ρ' : ℂ} {u : 𝕜}
    (hz : HasDerivAt z z' u) (hρ : HasDerivAt ρ ρ' u)
    (hG : ∀ᶠ v in nhds u, ev G (z v) (ρ v) = 0) :
    z' * ev (dz G + C (C c) * derivative G) (z u) (ρ u) =
      ev (derivative G) (z u) (ρ u) * (c * z' - ρ') := by
  have h0 : HasDerivAt (fun v => ev G (z v) (ρ v)) 0 u :=
    (hasDerivAt_const u (0:ℂ)).congr_of_eventuallyEq hG
  have h1 := (hasDerivAt_ev G hz hρ).unique h0
  rw [ev_add, ev_mul, ev_CC]
  linear_combination h1

/-- The chain identity (★). `F` is monic of degree `Fintype.card ι` in `E`, the family `ρ`
lists its roots along the curve `z`, and `G` vanishes on these roots. -/
theorem chain_identity {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    {ι : Type*} [Fintype ι] {F G : ℂ[X][X]} (hF : F.Monic) (hG : G.natDegree ≤ F.natDegree)
    (c : ℂ) {z : 𝕜 → ℂ} {ρ : ι → 𝕜 → ℂ} {z' : ℂ} {ρ' : ι → ℂ} {u : 𝕜}
    (hz : HasDerivAt z z' u) (hρ : ∀ i, HasDerivAt (ρ i) (ρ' i) u)
    (hroots : F.map (evalRingHom (z u)) = ∏ i, (X - C (ρ i u)))
    (hvan : ∀ i, ∀ᶠ v in nhds u, ev G (z v) (ρ i v) = 0) :
    z' ^ Fintype.card ι * (slopeNum F G c).eval (z u) =
      (slopeDen F G).eval (z u) * ∏ i, (c * z' - ρ' i) := by
  have hd : (derivative G).natDegree ≤ F.natDegree :=
    (natDegree_derivative_le G).trans ((Nat.sub_le _ _).trans hG)
  have hn : (dz G + C (C c) * derivative G).natDegree ≤ F.natDegree := by
    refine (natDegree_add_le _ _).trans (max_le ((natDegree_dz_le G).trans hG) ?_)
    exact (natDegree_C_mul_le _ _).trans hd
  unfold slopeNum slopeDen
  rw [nrm_eval_family hF hn hroots, nrm_eval_family hF hd hroots, ← prod_mul_distrib,
    ← Finset.card_univ, ← prod_const, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => branch_identity G c hz (hρ i) (hvan i)

end XXZ.Pencil
