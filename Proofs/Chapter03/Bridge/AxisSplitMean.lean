import Bridge.AxisSplitBulk
import Bridge.RespLimit
import Bridge.Uncond

/-!
The thermal mean of the derivative of a matrix-product operator ((3.12), (3.13), 04_inversion.tex:282-318, for any local
matrices).

`Bulk H e f b z Δ B K δ` contains the laws and constants of a pass near (b, z): `Laws`, the conservation of the magnetization by
the response, and `CapsR` for all fields near z.  With d = `centreR H e f b z Δ`

* `Bulk.bound`: the Hilbert-Schmidt norms of `derC H d n`, the derivative of the pass of n sites minus n d times the pass, and of
  its adjoint are O(√n), with constants that are uniform in a neighbourhood of z;
* `Bulk.finiteR_tendsto`: the thermal means per site of the derivative of the closed pass converge to d;
* `Bulk.derivative`: so do their derivatives in b of every order;
* `Bulk.analytic`: d is real analytic in b.

`Graded` is the conservation law of the local matrices, `respR_preserves` its consequence for the response.  Clustering is
`Bridge.clusters`.  The files `StringsIX.OppIXConserveRows`, `OppBulk`, `OppFiniteLimit` and `Bridge.Analytic`,
`Bridge.RespLimit` contain the same statements for the hyperbolic weight.
-/

set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false

noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.AxPass
open AnnalsGibbs
open Matrix Finset Product StringsIX StringsIX.Resonance StringsIX.Resonance.Model
open Step61.Site.Fusion.Spin.Pass (Bits words)
open Gibbs Gibbs.Centered Gibbs.Bond Gibbs.Centered.Cluster
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator
open StringsIX.Resonance.Opp (chainK path diffF Both atLength path_length chainK_nil chainK_cons fullF_range
  diffF_preserves transport_preserves sum_preserves down_join)

/-! ### Conservation of the magnetization -/

section Count
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The local matrices conserve the number of down spins plus a weight q of the auxiliary states, and e and f live on q = Q. -/
structure Graded (H : Letter → ℂ → Matrix ι ι ℂ) (e f : ι → ℂ) (q : ι → ℕ) (Q : ℕ) : Prop where
  count : ∀ a s i j, q i + down a.1 ≠ q j + down a.2 → H a s i j = 0
  line : ∀ i, q i ≠ Q → e i = 0
  dual : ∀ i, q i ≠ Q → f i = 0

variable {H : Letter → ℂ → Matrix ι ι ℂ} {e f : ι → ℂ} {q : ι → ℕ} {Q : ℕ} {n : ℕ}

theorem chain_count (h : Graded H e f q Q) (w : List Letter) (s : ℂ) (i j : ι)
    (hn : q i + count Prod.fst w ≠ q j + count Prod.snd w) : chainK H w s i j = 0 := by
  induction w generalizing i j with
  | nil =>
    simp only [count,List.map_nil,List.sum_nil,add_zero] at hn
    rw [chainK_nil]
    exact Matrix.one_apply_ne (fun he => hn (congrArg q he))
  | cons a w ih =>
    rw [chainK_cons,Matrix.mul_apply]
    refine sum_eq_zero fun k _ => ?_
    by_cases hk : q k + down a.1 = q j + down a.2
    · rw [ih i k,zero_mul]
      simp only [count,List.map_cons,List.sum_cons] at hn ⊢
      omega
    · rw [h.count a s k j hk,mul_zero]

theorem count_path (g : Letter → Bool) (r : Bool) (x y : Bits n) :
    count g (path r x y) = Bethe.numberDown (fun i => g (x i,y i)) := by
  rw [count,path,StringsIX.Resonance.Opp.line,List.map_ofFn,List.sum_ofFn]
  exact Equiv.sum_comp (order r n) (fun i => down (g (x i,y i)))

theorem passR_count (h : Graded H e f q Q) (n : ℕ) (r : Bool) (s : ℂ) (i j : ι) (x y : Bits n)
    (hn : q i + Bethe.numberDown x ≠ q j + Bethe.numberDown y) : passR H n r s i j x y = 0 := by
  refine chain_count h _ s i j ?_
  rw [count_path,count_path]
  exact hn

theorem derR_count (h : Graded H e f q Q) (n : ℕ) (r : Bool) (i j : ι) (x y : Bits n)
    (hn : q i + Bethe.numberDown x ≠ q j + Bethe.numberDown y) : derR H n r i j x y = 0 := by
  change deriv (fun s => passR H n r s i j x y) 0 = 0
  rw [show (fun s => passR H n r s i j x y) = fun _ => (0:ℂ) from funext fun s => passR_count h n r s i j x y hn,deriv_const]

theorem colR_count (h : Graded H e f q Q) (n : ℕ) (i : ι) (x y : Bits n) (hne : colR H e n i x y ≠ 0) :
    q i + Bethe.numberDown x = Q + Bethe.numberDown y := by
  by_contra hc
  apply hne
  rw [colR,Matrix.sum_apply]
  refine sum_eq_zero fun j _ => ?_
  rw [Matrix.smul_apply]
  by_cases he : q j = Q
  · rw [derR_count h n false i j x y (by rwa [he]),smul_zero]
  · rw [h.line j he,zero_smul]

theorem rowR_count (h : Graded H e f q Q) (n : ℕ) (j : ι) (x y : Bits n) (hne : rowR H f n j x y ≠ 0) :
    Q + Bethe.numberDown x = q j + Bethe.numberDown y := by
  by_contra hc
  apply hne
  rw [rowR,Matrix.sum_apply]
  refine sum_eq_zero fun i _ => ?_
  rw [Matrix.smul_apply]
  by_cases he : q i = Q
  · rw [passR_count h n false 0 i j x y (by rwa [he]),smul_zero]
  · rw [h.dual i he,zero_smul]

/-- The response conserves the magnetization. -/
theorem respR_preserves (h : Graded H e f q Q) (k : ℕ) : Preserves (respR H e f k) := by
  refine transport_preserves (Nat.add_comm 1 k) (sum_preserves _ fun i x y hne => ?_)
  rw [join,Matrix.of_apply] at hne
  obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp hne
  have h₁ := colR_count h 1 i _ _ hx
  have h₂ := rowR_count h k i _ _ hy
  rw [down_join false x,down_join false y]
  omega

end Count

/-! ### The mean, its limit and its derivatives in b -/

section Limit
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {H : Letter → ℂ → Matrix ι ι ℂ} {e f : ι → ℂ}
  {b z w Δ B K δ : ℝ} {n : ℕ}

/-- The constants and the conservation law of a pass near (b, z). -/
structure Bulk (H : Letter → ℂ → Matrix ι ι ℂ) (e f : ι → ℂ) (b z Δ B K δ : ℝ) : Prop where
  laws : Laws H e f
  charge : ∀ k, Preserves (respR H e f k)
  caps : ∀ᶠ w in 𝓝 z, CapsR H e f b w Δ B K δ

theorem Bulk.decay (h : Bulk H e f b z Δ B K δ) :
    ∀ᶠ w in 𝓝 z, ∀ k, freeNorm (rootAt b w Δ) (diffF (respR H e f) k) + freeNorm (rootAt b w Δ) (diffF (respR H e f) k)ᴴ ≤
      incCost ι B K δ * Real.exp (-δ*k) := by
  filter_upwards [h.caps] with w hw k
  exact (hw.increment h.laws k).2

theorem Bulk.trace_bound (h : Bulk H e f b z Δ B K δ) :
    ContinuousAt (fun w => centreR H e f b w Δ) z ∧
    ∃ T : ℝ, 0 < T ∧ ∀ᶠ w in 𝓝 z, ∀ n : ℕ, Both (rootAt b w Δ) (trC H e f (centreR H e f b w Δ) n) (T * Real.sqrt (n+1)) := by
  have h₀ := h.caps.self_of_nhds
  have hX := diffF_preserves (respR H e f) h.charge
  have hb := fun k => (h₀.increment h.laws k).1
  have hu := clusters b z Δ
  obtain ⟨T,hT,ht⟩ := blockDifference_succ hu hX hb h₀.dg h.decay
  refine ⟨blockMean_continuous hu hX hb h₀.dg h.decay,T,hT,?_⟩
  filter_upwards [ht] with w htw n
  rw [trC_block h.laws]
  exact Both.of_add (htw n false)

/-- **The centred derivative of the pass is O(√n)** in the two Hilbert-Schmidt norms, uniformly for w near z. -/
theorem Bulk.bound (h : Bulk H e f b z Δ B K δ) :
    ContinuousAt (fun w => centreR H e f b w Δ) z ∧
    ∃ C : ℝ, ∀ᶠ w in 𝓝 z, ∀ n : ℕ, 16 ≤ n → ∀ i j,
      Both (rootAt b w Δ) (derC H (centreR H e f b w Δ) n false i j) (C * Real.sqrt (n+1)) := by
  obtain ⟨hh,T,hT,ht⟩ := h.trace_bound
  refine ⟨hh,twoCostR ι B K (2 + ‖centreR H e f b z Δ‖) T * (2+δ⁻¹),?_⟩
  have h1 : ∀ᶠ w in 𝓝 z, 1 + ‖centreR H e f b w Δ‖ ≤ 2 + ‖centreR H e f b z Δ‖ := by
    have he : ∀ᶠ w in 𝓝 z, ‖centreR H e f b w Δ‖ < ‖centreR H e f b z Δ‖+1 := hh.norm.eventually (gt_mem_nhds (lt_add_one _))
    exact he.mono fun w hw => by linarith
  filter_upwards [h.caps,ht,h1] with w hw htw hd n hn i j
  exact (hw.grow h.laws hd hT htw n hn i j).le (mul_assoc _ _ _).symm.le

theorem finiteR_error (hl : Laws H e f) (b z Δ : ℝ) (d : ℂ) (hn : 0 < n) :
    ‖finiteR H e f b z Δ n - d‖ ≤ freeNorm (rootAt b z Δ) (trC H e f d n) / (n:ℝ) := by
  have he : finiteR H e f b z Δ n - d = mean (freeExponent b z Δ n) (trC H e f d n) / (n:ℂ) := by
    rw [trC_shift hl d n]
    simp only [finiteR,mean,Matrix.mul_sub,Matrix.mul_smul,
      Matrix.trace_sub,Matrix.trace_smul,mean_one (free_self b z Δ n),smul_eq_mul,mul_one]
    rw [sub_div,mul_div_cancel_left₀ _ (by exact_mod_cast hn.ne' : (n:ℂ) ≠ 0)]
  rw [he,norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (mean_le_freeNorm (H:=freeExponent b z Δ)
    (free_self b z Δ n) _) (Nat.cast_nonneg _)

private lemma sqrt_rate {T ε : ℝ} (he : 0 < ε) (h : 1 ≤ (n:ℝ))
    (hs : 2*T^2/ε^2 < n) : T * Real.sqrt (n+1) / n < ε := by
  rw [div_lt_iff₀ (by linarith : (0:ℝ) < n)]
  have hk : (T * Real.sqrt (n+1))^2 < (ε*(n:ℝ))^2 := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    have ha := (div_lt_iff₀ (sq_pos_of_pos he)).mp hs
    nlinarith only [mul_lt_mul_of_pos_right ha (show (0:ℝ) < n by linarith),
      mul_le_mul_of_nonneg_left h (sq_nonneg T)]
  by_contra! hle
  exact (not_lt_of_ge (pow_le_pow_left₀ (by positivity) hle 2)) hk

/-- **The thermal means per site of the derivative of the closed pass converge** to `centreR`. -/
theorem Bulk.finiteR_tendsto (h : Bulk H e f b z Δ B K δ) :
    Tendsto (fun n => finiteR H e f b z Δ n) atTop (𝓝 (centreR H e f b z Δ)) := by
  obtain ⟨_,T,_,ht⟩ := h.trace_bound
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [eventually_ge_atTop 1,tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (2*T^2/ε^2))] with n hn he'
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (finiteR_error h.laws b z Δ _ hn) ?_
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right
    (ht.self_of_nhds n).fwd (Nat.cast_nonneg _)) (sqrt_rate he (by exact_mod_cast hn) he')

theorem Bulk.returns (h : Bulk H e f b z Δ B K δ) :
    0 < incCost ι B K δ ∧ LocalReturns (freeExponent b z Δ) (diffF (respR H e f)) (incCost ι B K δ) δ := by
  have h0 := h.caps.self_of_nhds
  have h1 := h0.pos
  have h2 := card_pos (ι:=ι)
  have hB : 0 < incCost ι B K δ := by unfold incCost; positivity
  refine ⟨hB,diffF_preserves (respR H e f) h.charge,fun k => (h0.increment h.laws k).1,fun k => ?_,fun k => ?_⟩
  · exact (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans (h0.increment h.laws k).2
  · exact (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans (h0.increment h.laws k).2

/-- **`centreR` is real analytic in b.** -/
theorem Bulk.analytic (h : Bulk H e f b z Δ B K δ) : AnalyticAt ℝ (fun b => centreR H e f b z Δ) b := by
  obtain ⟨hB,hl⟩ := h.returns
  exact TraceLimit.analytic_local hl hB h.caps.self_of_nhds.dg (temperatures z Δ b)

theorem finiteR_density (hl : Laws H e f) (b z Δ : ℝ) (n : ℕ) :
    finiteR H e f b z Δ n = ∑ k ∈ Finset.range n, TraceLimit.density b z Δ (diffF (respR H e f)) k n := by
  unfold finiteR TraceLimit.density
  rw [traceR_full hl,fullF_range,mean_total,Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  unfold atLength
  rw [mean_total,← Fin.sum_univ_eq_sum_range (fun i => mean (freeExponent b z Δ n) (TraceLimit.readSite _ k i n))]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold TraceLimit.readSite
  rw [dite_eq_left i.isLt]

/-- **The derivatives in b of every order of the finite means converge** to those of `centreR`. -/
theorem Bulk.derivative (h : Bulk H e f b z Δ B K δ) (n : ℕ) :
    Tendsto (fun L => iteratedDeriv n (fun b : ℝ => finiteR H e f b z Δ L) b) atTop
      (𝓝 (iteratedDeriv n (fun b : ℝ => centreR H e f b z Δ) b)) := by
  obtain ⟨hB,hl⟩ := h.returns
  have hJ := cutConstant_pos (16*Bond.size b z Δ)
  have ht := hl.translates (free_self b z Δ) hB.le hJ (xxz_cut le_rfl) false
  obtain ⟨ε,d,C,h1⟩ := TraceLimit.links (temperatures z Δ b)
  obtain ⟨ε',d',h2,hd⟩ := h1.shrink h.caps.self_of_nhds.dg
  have h3 := h2.spatial_derivative ht (by positivity) hd tendsto_id n
  refine h3.congr fun L => ?_
  congr 1
  funext t
  exact (finiteR_density h.laws t z Δ L).symm

end Limit

#print axioms respR_preserves
#print axioms Bulk.bound
#print axioms Bulk.finiteR_tendsto
#print axioms Bulk.analytic
#print axioms Bulk.derivative
end XXZ.AnnalsGibbs.TBA.Bridge.AxPass
end
