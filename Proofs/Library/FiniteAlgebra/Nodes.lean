import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Defs

/-! Step 14, local inversion.  Pass the divisibility at distinct sites
to the homogeneous limit by interpolating the quotient at fixed nodes. -/
noncomputable section
open Filter Polynomial
open scoped Topology

namespace XXZ.Step37.Reduce

variable {J α : Type*} [Fintype J] {l : Filter α} [l.NeBot] {d : ℕ} {S : Set ℂ}

theorem nodes_limit (hS : S.Infinite) (P : α → ℂ[X]) (P₀ : ℂ[X]) (v : α → J → ℂ)
    (hd : ∀ᶠ a in l, (P a).natDegree ≤ d)
    (ht : ∀ z ∈ S, Tendsto (fun a => (P a).eval z) l (𝓝 (P₀.eval z)))
    (hv : ∀ j, Tendsto (fun a => v a j) l (𝓝 0))
    (hi : ∀ᶠ a in l, Function.Injective (v a))
    (he : ∀ᶠ a in l, ∀ j, (P a).eval (v a j) = 0) :
    X^(Fintype.card J) ∣ P₀ := by
  classical
  let N (a : α) := ∏ j, (X - C (v a j))
  let Q (a : α) := P a / N a
  have hdv : ∀ᶠ a in l, P a = N a * Q a := by
    filter_upwards [hi, he] with a ia ha
    have h : N a ∣ P a := Fintype.prod_dvd_of_coprime
      (pairwise_coprime_X_sub_C ia) fun j => dvd_iff_isRoot.mpr (ha j)
    exact (EuclideanDomain.mul_div_cancel' (monic_prod_X_sub_C _ _).ne_zero h).symm
  let T := S \ {0}
  have ht' : T.Infinite := hS.sdiff (Set.finite_singleton _)
  obtain ⟨I,hiI,hI⟩ := ht'.exists_subset_card_eq (d+1)
  have tend (z : ℂ) : Tendsto (fun a => (N a).eval z) l (𝓝 (z^Fintype.card J)) := by
    simp only [N,eval_prod,eval_sub,eval_X,eval_C]
    have h : Tendsto (fun a => ∏ j, (z - v a j)) l (𝓝 (∏ _j : J, (z - 0))) :=
      tendsto_finsetProd _ fun j _ => tendsto_const_nhds.sub (hv j)
    simpa using h
  let R := Lagrange.interpolate I id (fun x => P₀.eval x / x^(Fintype.card J))
  have tQ (z : ℂ) (hz : z ∈ T) :
      Tendsto (fun a => (Q a).eval z) l (𝓝 (P₀.eval z / z^(Fintype.card J))) := by
    have hn := pow_ne_zero (Fintype.card J) (show z ≠ 0 from hz.2)
    apply ((ht z hz.1).div (tend z) hn).congr'
    filter_upwards [hdv,(tend z).eventually_ne hn] with a ha h
    change eval z (P a) / eval z (N a) = _
    rw [ha,eval_mul,mul_div_cancel_left₀ _ h]
  refine ⟨R,eq_of_infinite_eval_eq _ _ (ht'.mono ?_)⟩
  intro z hz
  have tR : Tendsto (fun a => (Q a).eval z) l (𝓝 (R.eval z)) := by
    have it : ∀ᶠ a in l, Q a = Lagrange.interpolate I id (fun x => (Q a).eval x) := by
      filter_upwards [hd,hdv] with a ha heq
      apply Lagrange.eq_interpolate (Set.injOn_id _)
      rw [hI]
      by_cases h0 : Q a = 0
      · simp [h0]
      apply (natDegree_lt_iff_degree_lt h0).mp
      have hn : N a ≠ 0 := (monic_prod_X_sub_C _ _).ne_zero
      rw [heq,natDegree_mul hn h0] at ha
      omega
    let W (a : α) := Lagrange.interpolate I id (fun x => (Q a).eval x)
    have hw : Tendsto (fun a => (W a).eval z) l (𝓝 (R.eval z)) := by
      simp only [R,W,Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C]
      exact tendsto_finsetSum _ fun i hi => (tQ i (hiI hi)).mul_const _
    exact hw.congr' (it.mono fun a ha => congrArg (eval z) ha.symm)
  change eval z P₀ = _
  rw [eval_mul,eval_pow,eval_X]
  exact tendsto_nhds_unique (ht z hz.1)
    (((tend z).mul tR).congr' (hdv.mono fun a ha => by change _ * _ = eval z (P a); rw [ha,eval_mul]))

theorem scalar_limit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hS : S.Infinite) (A : α → Matrix ι ι ℂ[X]) (A₀ : Matrix ι ι ℂ[X]) (v : α → J → ℂ)
    (hd : ∀ᶠ a in l, ∀ i j, (A a i j).natDegree ≤ d)
    (ht : ∀ z ∈ S, ∀ i j, Tendsto (fun a => (A a i j).eval z) l (𝓝 ((A₀ i j).eval z)))
    (hv : ∀ j, Tendsto (fun a => v a j) l (𝓝 0))
    (hi : ∀ᶠ a in l, Function.Injective (v a))
    (he : ∀ᶠ a in l, ∀ j, ∃ c : ℂ, (A a).map (evalRingHom (v a j)) = c • (1 : Matrix ι ι ℂ)) :
    ∃ p : ℂ[X], ∀ i j, X^(Fintype.card J) ∣ (A₀ - p • (1 : Matrix ι ι ℂ[X])) i j := by
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨0,fun i => isEmptyElim i⟩
  | inr h =>
    obtain ⟨b⟩ := h
    refine ⟨A₀ b b,fun i j => ?_⟩
    simp only [Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,mul_ite,mul_one,mul_zero]
    apply nodes_limit (d:=d) hS (fun a => A a i j - if i = j then A a b b else 0) _ v ?_ ?_ hv hi
    · filter_upwards [he] with a ha k
      obtain ⟨c,hc⟩ := ha k
      have hc' (i j) := congrArg (fun M : Matrix ι ι ℂ => M i j) hc
      simp only [Matrix.map_apply,coe_evalRingHom,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,
        mul_ite,mul_one,mul_zero] at hc'
      by_cases hij : i = j <;> simp [hij, hc']
    · filter_upwards [hd] with a ha
      refine (natDegree_sub_le _ _).trans (max_le (ha _ _) ?_)
      split
      · exact ha _ _
      · simp
    · intro z hz
      simp only [eval_sub]
      apply (ht z hz i j).sub
      split
      · exact ht z hz b b
      · exact tendsto_const_nhds

end XXZ.Step37.Reduce
