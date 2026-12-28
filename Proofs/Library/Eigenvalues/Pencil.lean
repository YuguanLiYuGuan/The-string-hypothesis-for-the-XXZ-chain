import Mathlib
import XXZ.Step36Bivariate
import XXZ.Step22Trace

/-! Step 36, general part 2. A matrix pencil `A + z B` and the local orders of its slope function.

`charF A B` is `det(E - A - zB)` as a polynomial in `E` over `ℂ[z]`. For an auxiliary polynomial
`G` that vanishes on the roots (`Aux`), the slope function is
`R_c = (-1)^D slopeNum / slopeDen`. This file proves the two local estimates of
`axis_route.md`, section 3:

* `real_order`: at a real point with an analytic root family, the order of the numerator is at
  least the order of the denominator plus the number of branches of slope `c`;
* `complex_order`: at any point with a Puiseux root family, the order of the denominator
  exceeds the order of the numerator by at most the size minus the number of independent
  eigenvectors.

Nothing here refers to the XXZ chain. `Step22Trace` is the determinant-order lemma, which is
also independent of the chain. -/
noncomputable section
open Polynomial Finset Filter Topology
namespace XXZ.Pencil

section Orders

theorem analyticAt_eval_comp {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    (P : ℂ[X]) {φ : 𝕜 → ℂ} {u₀ : 𝕜} (hφ : AnalyticAt 𝕜 φ u₀) :
    AnalyticAt 𝕜 (fun u => P.eval (φ u)) u₀ := by
  simp_rw [eval_eq_sum_range]
  exact Finset.analyticAt_fun_sum _ fun k _ => analyticAt_const.mul (hφ.pow k)

/-- Order of a polynomial along `φ(u) = a + (u - u₀)^N`. -/
theorem order_eval_comp {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ]
    {φ : 𝕜 → ℂ} {u₀ : 𝕜} {a : ℂ} {N : ℕ} (hN : N ≠ 0)
    (hφ : AnalyticAt 𝕜 φ u₀) (hφa : ∀ u, φ u - a = algebraMap 𝕜 ℂ ((u - u₀) ^ N))
    {P : ℂ[X]} (hP : P ≠ 0) :
    analyticOrderAt (fun u => P.eval (φ u)) u₀ = ((N * P.rootMultiplicity a : ℕ) : ℕ∞) := by
  obtain ⟨P₁, hP₁, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP a
  have hφ₀ : φ u₀ = a := by
    have h := hφa u₀
    rw [sub_self, zero_pow hN, map_zero] at h
    exact sub_eq_zero.mp h
  have hne : P₁.eval (φ u₀) ≠ 0 := by
    rw [hφ₀]
    exact fun h => hnd (dvd_iff_isRoot.mpr h)
  refine ((analyticAt_eval_comp P hφ).analyticOrderAt_eq_natCast).mpr
    ⟨fun u => P₁.eval (φ u), analyticAt_eval_comp P₁ hφ, hne, Eventually.of_forall fun u => ?_⟩
  have h1 : P.eval (φ u) = (φ u - a) ^ P.rootMultiplicity a * P₁.eval (φ u) := by
    conv_lhs => rw [hP₁]
    simp
  rw [h1, hφa u, ← map_pow, ← pow_mul, Algebra.smul_def]

/-- The order of a finite product is the sum of the orders. -/
theorem order_prod {𝕜 : Type*} [NontriviallyNormedField 𝕜] {κ : Type*} (s : Finset κ)
    {f : κ → 𝕜 → 𝕜} {z₀ : 𝕜} (hf : ∀ i ∈ s, AnalyticAt 𝕜 (f i) z₀) :
    analyticOrderAt (fun z => ∏ i ∈ s, f i z) z₀ = ∑ i ∈ s, analyticOrderAt (f i) z₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [analyticOrderAt_eq_zero]
  | insert a s ha ih =>
    have h1 : AnalyticAt 𝕜 (f a) z₀ := hf a (mem_insert_self a s)
    have h2 : AnalyticAt 𝕜 (fun z => ∏ i ∈ s, f i z) z₀ :=
      Finset.analyticAt_fun_prod _ fun i hi => hf i (mem_insert_of_mem hi)
    have e : (fun z => ∏ i ∈ insert a s, f i z) = f a * fun z => ∏ i ∈ s, f i z := by
      funext z
      simp [prod_insert ha]
    rw [e, analyticOrderAt_mul h1 h2, sum_insert ha, ih fun i hi => hf i (mem_insert_of_mem hi)]

end Orders

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The pencil `A + z B` with the parameter as a polynomial variable. -/
def polyPencil (A B : Matrix ι ι ℂ) : Matrix ι ι ℂ[X] :=
  A.map (C : ℂ →+* ℂ[X]) + (X : ℂ[X]) • B.map (C : ℂ →+* ℂ[X])

/-- `F(z, E) = det(E - A - zB)`, monic of degree `card ι` in `E`. -/
def charF (A B : Matrix ι ι ℂ) : ℂ[X][X] := (polyPencil A B).charpoly

theorem polyPencil_map (A B : Matrix ι ι ℂ) (z : ℂ) :
    (polyPencil A B).map (evalRingHom z) = A + z • B := by
  ext i j
  simp [polyPencil]
  exact mul_comm _ _

theorem charF_map (A B : Matrix ι ι ℂ) (z : ℂ) :
    (charF A B).map (evalRingHom z) = (A + z • B).charpoly := by
  unfold charF
  rw [← Matrix.charpoly_map, polyPencil_map]

theorem charF_monic (A B : Matrix ι ι ℂ) : (charF A B).Monic := Matrix.charpoly_monic _

theorem charF_natDegree (A B : Matrix ι ι ℂ) : (charF A B).natDegree = Fintype.card ι :=
  Matrix.charpoly_natDegree_eq_dim _

/-- What the local estimates need of the auxiliary polynomial `G`. In the application `G` is
the product of the distinct irreducible factors of `charF A B`. -/
structure Aux (A B : Matrix ι ι ℂ) (G : ℂ[X][X]) : Prop where
  degree : G.natDegree ≤ Fintype.card ι
  vanish : ∀ z E, ev (charF A B) z E = 0 → ev G z E = 0

/-- An analytic root family of the pencil at a real point. -/
structure RealFamily (A B : Matrix ι ι ℂ) (t₀ : ℝ) (μ : ι → ℝ → ℝ) : Prop where
  analytic : ∀ i, AnalyticAt ℝ (μ i) t₀
  roots : ∀ᶠ t : ℝ in 𝓝 t₀, (A + (t:ℂ) • B).charpoly = ∏ i, (X - C ((μ i t : ℝ) : ℂ))

/-- The chain identity on the real axis: `P_c = Q ∏ (c - μ_i')` near the point. -/
theorem real_identity {A B : Matrix ι ι ℂ} {G : ℂ[X][X]} (hG : Aux A B G) (c : ℝ)
    {t₀ : ℝ} {μ : ι → ℝ → ℝ} (h : RealFamily A B t₀ μ) :
    ∀ᶠ t : ℝ in 𝓝 t₀, (slopeNum (charF A B) G c).eval (t:ℂ) =
      (slopeDen (charF A B) G).eval (t:ℂ) * ∏ i, ((c:ℂ) - ((deriv (μ i) t : ℝ) : ℂ)) := by
  have han : ∀ᶠ t in 𝓝 t₀, ∀ i, AnalyticAt ℝ (μ i) t :=
    eventually_all.mpr fun i => (h.analytic i).eventually_analyticAt
  have hdeg : G.natDegree ≤ (charF A B).natDegree := by
    rw [charF_natDegree]
    exact hG.degree
  filter_upwards [h.roots.eventually_nhds, han] with t hr ha
  have hz : HasDerivAt (fun v : ℝ => (v:ℂ)) 1 t := by
    have h1 := (hasDerivAt_id t).ofReal_comp
    simpa using h1
  have hρ (i : ι) : HasDerivAt (fun v : ℝ => ((μ i v : ℝ) : ℂ)) ((deriv (μ i) t : ℝ) : ℂ) t :=
    (ha i).differentiableAt.hasDerivAt.ofReal_comp
  have hroots : (charF A B).map (evalRingHom (t:ℂ)) = ∏ i, (X - C ((μ i t : ℝ) : ℂ)) := by
    rw [charF_map]
    exact hr.self_of_nhds
  have hvan (i : ι) : ∀ᶠ v : ℝ in 𝓝 t, ev G (v:ℂ) ((μ i v : ℝ) : ℂ) = 0 := by
    filter_upwards [hr] with v hv
    exact hG.vanish _ _
      (ev_root_of_family (ρ := fun j => ((μ j v : ℝ) : ℂ)) (by rw [charF_map]; exact hv) i)
  have key := chain_identity (𝕜 := ℝ) (ι := ι) (F := charF A B) (G := G) (charF_monic A B) hdeg
    (c:ℂ) (z := fun v : ℝ => (v:ℂ)) (ρ := fun i (v : ℝ) => ((μ i v : ℝ) : ℂ)) (z' := 1)
    (ρ' := fun i => ((deriv (μ i) t : ℝ) : ℂ)) (u := t) hz hρ hroots hvan
  rw [one_pow, one_mul] at key
  rw [key]
  simp only [mul_one]

/-- Real points: no pole, and a zero of order at least the number of branches of slope `c`. -/
theorem real_order {A B : Matrix ι ι ℂ} {G : ℂ[X][X]} (hG : Aux A B G) (c : ℝ)
    {t₀ : ℝ} {μ : ι → ℝ → ℝ} (h : RealFamily A B t₀ μ)
    (hP : slopeNum (charF A B) G c ≠ 0) :
    (slopeDen (charF A B) G).rootMultiplicity (t₀:ℂ) +
        (univ.filter fun i => deriv (μ i) t₀ = c).card ≤
      (slopeNum (charF A B) G c).rootMultiplicity (t₀:ℂ) := by
  have hφ : AnalyticAt ℝ (fun u : ℝ => (u:ℂ)) t₀ := Complex.ofRealCLM.analyticAt t₀
  have hφa : ∀ u : ℝ, (u:ℂ) - (t₀:ℂ) = algebraMap ℝ ℂ ((u - t₀) ^ 1) := by
    intro u
    simp
  have hid := real_identity hG c h
  have hfac (i : ι) : AnalyticAt ℝ (fun t => c - deriv (μ i) t) t₀ :=
    analyticAt_const.sub (h.analytic i).deriv
  have hπ : AnalyticAt ℝ (fun t => ∏ i, (c - deriv (μ i) t)) t₀ :=
    Finset.analyticAt_fun_prod _ fun i _ => hfac i
  have hfQ : AnalyticAt ℝ (fun u : ℝ => (slopeDen (charF A B) G).eval (u:ℂ)) t₀ :=
    analyticAt_eval_comp _ hφ
  have heq : (fun u : ℝ => (slopeNum (charF A B) G c).eval (u:ℂ)) =ᶠ[𝓝 t₀]
      (fun t => ∏ i, (c - deriv (μ i) t)) •
        fun u : ℝ => (slopeDen (charF A B) G).eval (u:ℂ) := by
    filter_upwards [hid] with t ht
    simp only [Pi.smul_apply', Complex.real_smul]
    rw [ht]
    push_cast
    ring
  have hQ : slopeDen (charF A B) G ≠ 0 := by
    intro h0
    have htop : analyticOrderAt (fun u : ℝ => (slopeNum (charF A B) G c).eval (u:ℂ)) t₀ = ⊤ := by
      rw [analyticOrderAt_eq_top]
      filter_upwards [hid] with t ht
      rw [ht, h0]
      simp
    rw [order_eval_comp one_ne_zero hφ hφa hP] at htop
    exact ENat.natCast_ne_top _ htop
  have hord := analyticOrderAt_congr heq
  rw [order_eval_comp one_ne_zero hφ hφa hP, analyticOrderAt_smul hπ hfQ,
    order_eval_comp one_ne_zero hφ hφa hQ, order_prod univ fun i _ => hfac i, one_mul,
    one_mul] at hord
  have hκ : (((univ.filter fun i => deriv (μ i) t₀ = c).card : ℕ) : ℕ∞) ≤
      ∑ i, analyticOrderAt (fun t => c - deriv (μ i) t) t₀ := by
    calc (((univ.filter fun i => deriv (μ i) t₀ = c).card : ℕ) : ℕ∞)
        = ∑ i ∈ univ.filter (fun i => deriv (μ i) t₀ = c), (1 : ℕ∞) := by simp
      _ ≤ ∑ i ∈ univ.filter (fun i => deriv (μ i) t₀ = c),
            analyticOrderAt (fun t => c - deriv (μ i) t) t₀ := by
          refine sum_le_sum fun i hi => ?_
          have h0 : (fun t => c - deriv (μ i) t) t₀ = 0 := by
            simp [(mem_filter.mp hi).2]
          exact Order.one_le_iff_pos.mpr
            (pos_iff_ne_zero.mpr ((hfac i).analyticOrderAt_ne_zero.mpr h0))
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by simp
  have hfinal : (((slopeDen (charF A B) G).rootMultiplicity (t₀:ℂ) +
      (univ.filter fun i => deriv (μ i) t₀ = c).card : ℕ) : ℕ∞) ≤
      (((slopeNum (charF A B) G c).rootMultiplicity (t₀:ℂ) : ℕ) : ℕ∞) := by
    rw [hord, Nat.cast_add, add_comm]
    exact add_le_add hκ le_rfl
  exact_mod_cast hfinal

/-- A Puiseux root family at `a`: after `z = a + u^N` the roots are analytic in `u`. -/
structure ComplexFamily (A B : Matrix ι ι ℂ) (a : ℂ) (N : ℕ) (ρ : ι → ℂ → ℂ) : Prop where
  pos : N ≠ 0
  analytic : ∀ i, AnalyticAt ℂ (ρ i) 0
  roots : ∀ᶠ u : ℂ in 𝓝 0, (A + (a + u ^ N) • B).charpoly = ∏ i, (X - C (ρ i u))

/-- Number of independent eigenvectors of `M` for the eigenvalue `e`. -/
def geom (M : Matrix ι ι ℂ) (e : ℂ) : ℕ :=
  Module.finrank ℂ (LinearMap.ker (Matrix.toLin' (M - e • (1 : Matrix ι ι ℂ))))

/-- The chain identity along `z = a + u^N`. -/
theorem complex_identity {A B : Matrix ι ι ℂ} {G : ℂ[X][X]} (hG : Aux A B G) (c : ℂ)
    {a : ℂ} {N : ℕ} {ρ : ι → ℂ → ℂ} (h : ComplexFamily A B a N ρ) :
    ∀ᶠ u : ℂ in 𝓝 0,
      ((N:ℂ) * u ^ (N - 1)) ^ Fintype.card ι *
          (slopeNum (charF A B) G c).eval (a + u ^ N) =
        (slopeDen (charF A B) G).eval (a + u ^ N) *
          ∏ i, (c * ((N:ℂ) * u ^ (N - 1)) - deriv (ρ i) u) := by
  have han : ∀ᶠ u in 𝓝 (0:ℂ), ∀ i, AnalyticAt ℂ (ρ i) u :=
    eventually_all.mpr fun i => (h.analytic i).eventually_analyticAt
  have hdeg : G.natDegree ≤ (charF A B).natDegree := by
    rw [charF_natDegree]
    exact hG.degree
  filter_upwards [h.roots.eventually_nhds, han] with u hr ha
  have hz : HasDerivAt (fun v : ℂ => a + v ^ N) ((N:ℂ) * u ^ (N - 1)) u :=
    (hasDerivAt_pow N u).const_add a
  have hρ (i : ι) : HasDerivAt (ρ i) (deriv (ρ i) u) u := (ha i).differentiableAt.hasDerivAt
  have hroots : (charF A B).map (evalRingHom (a + u ^ N)) = ∏ i, (X - C (ρ i u)) := by
    rw [charF_map]
    exact hr.self_of_nhds
  have hvan (i : ι) : ∀ᶠ v : ℂ in 𝓝 u, ev G (a + v ^ N) (ρ i v) = 0 := by
    filter_upwards [hr] with v hv
    exact hG.vanish _ _
      (ev_root_of_family (ρ := fun j => ρ j v) (by rw [charF_map]; exact hv) i)
  exact chain_identity (𝕜 := ℂ) (ι := ι) (F := charF A B) (G := G) (charF_monic A B) hdeg c
    (z := fun v : ℂ => a + v ^ N) (ρ := ρ) (z' := (N:ℂ) * u ^ (N - 1))
    (ρ' := fun i => deriv (ρ i) u) (u := u) hz hρ hroots hvan

/-- Substituting `u^N` multiplies a lower bound for the order by `N`. -/
theorem order_pow_comp {f : ℂ → ℂ} {g N : ℕ} (hN : N ≠ 0) (hf : AnalyticAt ℂ f 0)
    (h : (g : ℕ∞) ≤ analyticOrderAt f 0) :
    ((N * g : ℕ) : ℕ∞) ≤ analyticOrderAt (fun u => f (u ^ N)) 0 := by
  obtain ⟨k, hk, hfk⟩ := (natCast_le_analyticOrderAt hf).mp h
  have hpow : AnalyticAt ℂ (fun u : ℂ => u ^ N) 0 := by fun_prop
  have h0 : (fun u : ℂ => u ^ N) 0 = 0 := zero_pow hN
  have hcomp : AnalyticAt ℂ (fun u => f (u ^ N)) 0 := hf.comp_of_eq hpow h0
  refine (natCast_le_analyticOrderAt hcomp).mpr
    ⟨fun u => k (u ^ N), hk.comp_of_eq hpow h0, ?_⟩
  have ht : Tendsto (fun u : ℂ => u ^ N) (𝓝 0) (𝓝 0) := by
    have hc := (continuous_pow N).tendsto (0:ℂ)
    rwa [zero_pow hN] at hc
  filter_upwards [ht.eventually hfk] with u hu
  show f (u ^ N) = (u - 0) ^ (N * g) • k (u ^ N)
  rw [hu, sub_zero, sub_zero, ← pow_mul]

/-- The nullity of the value at `a` bounds the order of the determinant from below. -/
theorem nullity_le_order {M : ℂ → Matrix ι ι ℂ} {a : ℂ}
    (hm : ∀ i j, AnalyticAt ℂ (fun z => M z i j) a)
    (f : Module.End ℂ (ι → ℂ)) (hf : M a = LinearMap.toMatrix' f) :
    (Module.finrank ℂ (LinearMap.ker f) : ℕ∞) ≤ analyticOrderAt (fun z => (M z).det) a := by
  let b := (Module.finBasis ℂ (LinearMap.range f)).equivFun
  let x := (LinearMap.range f).subtype.comp b.symm.toLinearMap
  let y := b.toLinearMap.comp f.rangeRestrict
  have hxy : M a = LinearMap.toMatrix' x * LinearMap.toMatrix' y := by
    rw [hf, ← LinearMap.toMatrix'_comp]
    congr 1
    apply LinearMap.ext
    intro v
    simp [x,y]
  have hd := f.finrank_range_add_finrank_ker
  simp only [Module.finrank_fintype_fun_eq_card] at hd
  have h := Step22.order_ge_card_sub_of_factor hm _ _ hxy
  rw [Fintype.card_fin, ← hd, Nat.add_sub_cancel_left] at h
  exact h

/-- The branches through the eigenvalue `e` leave the line of slope `c` to total order at
least `N` times the number of independent eigenvectors. -/
theorem fiber_order {A B : Matrix ι ι ℂ} (c : ℂ) {a : ℂ} {N : ℕ} {ρ : ι → ℂ → ℂ}
    (h : ComplexFamily A B a N ρ) (e : ℂ) :
    ((N * geom (A + a • B) e : ℕ) : ℕ∞) ≤
      ∑ i ∈ univ.filter (fun i => ρ i 0 = e),
        analyticOrderAt (fun u => ρ i u - ρ i 0 - c * u ^ N) 0 := by
  let L : ℂ → Matrix ι ι ℂ := fun w => A + (a + w) • B - (e + c * w) • (1 : Matrix ι ι ℂ)
  have hL : ∀ i j, AnalyticAt ℂ (fun w => L w i j) 0 := by
    intro i j
    simp only [L, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  have h0 : L 0 =
      LinearMap.toMatrix' (Matrix.toLin' (A + a • B - e • (1 : Matrix ι ι ℂ))) := by
    simp [L]
  have hnull := nullity_le_order hL _ h0
  have hdet : AnalyticAt ℂ (fun w => (L w).det) 0 := Step22.analytic_det hL
  have hpull := order_pow_comp h.pos hdet hnull
  have hprod : (fun u : ℂ => (L (u ^ N)).det) =ᶠ[𝓝 0]
      fun u => ∏ i, (ρ i u - e - c * u ^ N) := by
    filter_upwards [h.roots] with u hu
    have h1 := Matrix.eval_charpoly (A + (a + u ^ N) • B) (e + c * u ^ N)
    rw [hu, eval_prod] at h1
    have h2 : L (u ^ N) =
        -(Matrix.scalar ι (e + c * u ^ N) - (A + (a + u ^ N) • B)) := by
      ext i j
      simp only [L, Matrix.neg_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> ring
    show (L (u ^ N)).det = ∏ i, (ρ i u - e - c * u ^ N)
    rw [h2, Matrix.det_neg, ← h1, ← Finset.card_univ, ← prod_const, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    simp only [eval_sub, eval_X, eval_C]
    ring
  have hfac (i : ι) : AnalyticAt ℂ (fun u => ρ i u - e - c * u ^ N) 0 := by
    have h1 := h.analytic i
    fun_prop
  have hord : analyticOrderAt (fun u : ℂ => (L (u ^ N)).det) 0 =
      ∑ i, analyticOrderAt (fun u => ρ i u - e - c * u ^ N) 0 := by
    rw [analyticOrderAt_congr hprod, order_prod univ fun i _ => hfac i]
  rw [hord] at hpull
  have hzero (i : ι) (hi : ¬ ρ i 0 = e) :
      analyticOrderAt (fun u => ρ i u - e - c * u ^ N) 0 = 0 := by
    apply (hfac i).analyticOrderAt_eq_zero.mpr
    simp [zero_pow h.pos, sub_ne_zero.mpr hi]
  calc ((N * geom (A + a • B) e : ℕ) : ℕ∞)
      ≤ ∑ i, analyticOrderAt (fun u => ρ i u - e - c * u ^ N) 0 := hpull
    _ = ∑ i ∈ univ.filter (fun i => ρ i 0 = e),
          analyticOrderAt (fun u => ρ i u - e - c * u ^ N) 0 := by
        rw [sum_filter]
        refine sum_congr rfl fun i _ => ?_
        split_ifs with hi
        · rfl
        · exact hzero i hi
    _ = _ := by
        refine sum_congr rfl fun i hi => ?_
        rw [(mem_filter.mp hi).2]

/-- Complex points: the pole order of the slope function is at most the size of the matrix
minus the number of independent eigenvectors. -/
theorem complex_order {A B : Matrix ι ι ℂ} {G : ℂ[X][X]} (hG : Aux A B G) (c : ℂ)
    {a : ℂ} {N : ℕ} {ρ : ι → ℂ → ℂ} (h : ComplexFamily A B a N ρ)
    (hP : slopeNum (charF A B) G c ≠ 0) (hQ : slopeDen (charF A B) G ≠ 0) :
    (slopeDen (charF A B) G).rootMultiplicity a +
        ∑ e ∈ (A + a • B).charpoly.roots.toFinset, geom (A + a • B) e ≤
      (slopeNum (charF A B) G c).rootMultiplicity a + Fintype.card ι := by
  have hN := h.pos
  have hφ : AnalyticAt ℂ (fun u : ℂ => a + u ^ N) 0 := by fun_prop
  have hφa : ∀ u : ℂ, (a + u ^ N) - a = algebraMap ℂ ℂ ((u - 0) ^ N) := by
    intro u
    simp
  have hid := complex_identity hG c h
  let z' : ℂ → ℂ := fun u => (N:ℂ) * u ^ (N - 1)
  have hz' : AnalyticAt ℂ z' 0 := by
    show AnalyticAt ℂ (fun u : ℂ => (N:ℂ) * u ^ (N - 1)) 0
    fun_prop
  have hz'ord : analyticOrderAt z' 0 = ((N - 1 : ℕ) : ℕ∞) := by
    refine hz'.analyticOrderAt_eq_natCast.mpr
      ⟨fun _ => (N:ℂ), analyticAt_const, Nat.cast_ne_zero.mpr hN, Eventually.of_forall fun u => ?_⟩
    show (N:ℂ) * u ^ (N - 1) = (u - 0) ^ (N - 1) • (N:ℂ)
    rw [sub_zero, smul_eq_mul, mul_comm]
  let fac : ι → ℂ → ℂ := fun i u => c * ((N:ℂ) * u ^ (N - 1)) - deriv (ρ i) u
  have hfac (i : ι) : AnalyticAt ℂ (fac i) 0 := by
    show AnalyticAt ℂ (fun u => c * ((N:ℂ) * u ^ (N - 1)) - deriv (ρ i) u) 0
    have h1 := (h.analytic i).deriv
    fun_prop
  have hPφ : AnalyticAt ℂ (fun u => (slopeNum (charF A B) G c).eval (a + u ^ N)) 0 :=
    analyticAt_eval_comp _ hφ
  have hQφ : AnalyticAt ℂ (fun u => (slopeDen (charF A B) G).eval (a + u ^ N)) 0 :=
    analyticAt_eval_comp _ hφ
  have heq : (z' ^ Fintype.card ι * fun u => (slopeNum (charF A B) G c).eval (a + u ^ N))
      =ᶠ[𝓝 0] ((fun u => (slopeDen (charF A B) G).eval (a + u ^ N)) *
        fun u => ∏ i, fac i u) := by
    filter_upwards [hid] with u hu
    simp only [Pi.mul_apply, Pi.pow_apply]
    exact hu
  have hord := analyticOrderAt_congr heq
  rw [analyticOrderAt_mul (hz'.pow _) hPφ, analyticOrderAt_pow hz', hz'ord,
    order_eval_comp hN hφ hφa hP,
    analyticOrderAt_mul hQφ (Finset.analyticAt_fun_prod _ fun i _ => hfac i),
    order_eval_comp hN hφ hφa hQ, order_prod univ fun i _ => hfac i] at hord
  -- the differences `ρ_i(u) - ρ_i(0) - c u^N`
  let d : ι → ℂ → ℂ := fun i u => ρ i u - ρ i 0 - c * u ^ N
  have hd (i : ι) : AnalyticAt ℂ (d i) 0 := by
    show AnalyticAt ℂ (fun u => ρ i u - ρ i 0 - c * u ^ N) 0
    have h1 := h.analytic i
    fun_prop
  have hdfac (i : ι) : analyticOrderAt (fac i) 0 + 1 = analyticOrderAt (d i) 0 := by
    have h1 := (hd i).analyticOrderAt_deriv_add_one
    have hd0 : d i 0 = 0 := by simp [d, zero_pow hN]
    have e1 : (fun u => d i u - d i 0) = d i := by
      funext u
      rw [hd0, sub_zero]
    rw [e1] at h1
    have e2 : deriv (d i) =ᶠ[𝓝 0] -(fac i) := by
      filter_upwards [(h.analytic i).eventually_analyticAt] with u hu
      have hdu : HasDerivAt (d i) (deriv (ρ i) u - 0 - c * ((N:ℂ) * u ^ (N - 1))) u :=
        ((hu.differentiableAt.hasDerivAt).sub (hasDerivAt_const u _)).sub
          ((hasDerivAt_pow N u).const_mul c)
      rw [hdu.deriv]
      simp [fac]
    rw [analyticOrderAt_congr e2, analyticOrderAt_neg] at h1
    exact h1
  have hsum : (∑ i, analyticOrderAt (fac i) 0) + (Fintype.card ι : ℕ∞) =
      ∑ i, analyticOrderAt (d i) 0 := by
    rw [← sum_congr rfl fun i _ => hdfac i, sum_add_distrib]
    simp
  -- every branch starts at an eigenvalue of `A + a B`
  have hmaps : ∀ i ∈ (univ : Finset ι), ρ i 0 ∈ (A + a • B).charpoly.roots.toFinset := by
    intro i _
    have h0 := h.roots.self_of_nhds
    rw [zero_pow hN, add_zero] at h0
    rw [Multiset.mem_toFinset, mem_roots (Matrix.charpoly_monic _).ne_zero, h0, IsRoot.def,
      eval_prod]
    exact prod_eq_zero (mem_univ i) (by simp)
  have hfib : ((N * ∑ e ∈ (A + a • B).charpoly.roots.toFinset, geom (A + a • B) e : ℕ) : ℕ∞) ≤
      ∑ i, analyticOrderAt (d i) 0 := by
    rw [← sum_fiberwise_of_maps_to hmaps, Finset.mul_sum, Nat.cast_sum]
    exact sum_le_sum fun e _ => fiber_order c h e
  have hcast : ((N * ((slopeDen (charF A B) G).rootMultiplicity a +
      ∑ e ∈ (A + a • B).charpoly.roots.toFinset, geom (A + a • B) e) : ℕ) : ℕ∞) ≤
      ((N * ((slopeNum (charF A B) G c).rootMultiplicity a + Fintype.card ι) : ℕ) : ℕ∞) := by
    calc ((N * ((slopeDen (charF A B) G).rootMultiplicity a +
          ∑ e ∈ (A + a • B).charpoly.roots.toFinset, geom (A + a • B) e) : ℕ) : ℕ∞)
        = ((N * (slopeDen (charF A B) G).rootMultiplicity a : ℕ) : ℕ∞) +
          ((N * ∑ e ∈ (A + a • B).charpoly.roots.toFinset, geom (A + a • B) e : ℕ) : ℕ∞) := by
          rw [mul_add, Nat.cast_add]
      _ ≤ ((N * (slopeDen (charF A B) G).rootMultiplicity a : ℕ) : ℕ∞) +
          ∑ i, analyticOrderAt (d i) 0 := add_le_add le_rfl hfib
      _ = (Fintype.card ι • ((N - 1 : ℕ) : ℕ∞) +
            ((N * (slopeNum (charF A B) G c).rootMultiplicity a : ℕ) : ℕ∞)) +
          (Fintype.card ι : ℕ∞) := by
          rw [← hsum, ← add_assoc, ← hord]
      _ = _ := by
          obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := Nat.exists_eq_succ_of_ne_zero hN
          simp only [Nat.add_sub_cancel, nsmul_eq_mul]
          push_cast
          ring
  exact Nat.le_of_mul_le_mul_left (by exact_mod_cast hcast) (Nat.pos_of_ne_zero hN)

end XXZ.Pencil
