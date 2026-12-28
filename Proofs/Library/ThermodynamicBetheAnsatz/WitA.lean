import AnnalsGibbs.ClaudeTBATie
import AnnalsGibbs.ClaudeTBAThmA
import AnnalsGibbs.ClaudeTBAXiP
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
The input (3.15) of Theorem A(i) for Δ ≥ 1 is equivalent to its conclusion (1.6).

`thmA_isotropic` and `thmA_easyAxis` derive the weak convergence of the root measures from (3.15), stated as `LimitAB`.  Here the
converse is proved.  Let V be the potential of the string measure and Y_l = h_l/(Q_l Q_{l+1}).  At the midpoint x + iy, |y| < t,
of the segment (i,j) the edges l have the heights y - (i+j)t + 2lt, and the edge i is the farthest from the real axis.  By the
strict comparison of the edges its exponent is the largest, so that F_ij = h_i Q_j Q_{i+1}⁻¹ (1 + o(1)), and by (5.3) for the
string measure the exponent of this product is 𝓗(x, y+(i-j)t) + I_{j-i}(x,y).

Main results: `limitAB_isotropic`, `limitAB_easyAxis`, `thmA_isotropic_iff`, `thmA_easyAxis_iff`.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Lim
open Seg Axis
open scoped LogQuad

/-! ### One dominant edge -/

/-- If the first edge of the segment (i,j) has the strictly largest exponent, then F_ij ≠ 0 for large L, and its
exponent is that of h_i Q_j/Q_{i+1}. -/
theorem lg_dominant {N : ℕ → ℝ} (hN : Tendsto N atTop atTop) {h Q : ℕ → ℕ → ℂ} {κ : ℕ → ℝ} {U V : ℕ → ℝ} {i j : ℕ} (hij : i < j)
    (hh : ∀ l, i ≤ l → l < j → (∀ᶠ k in atTop, h k l ≠ 0) ∧ Tendsto (fun k => lg (N k) (h k l)) atTop (𝓝 (U l)))
    (hQ : ∀ l, i ≤ l → l ≤ j → (∀ᶠ k in atTop, Q k l ≠ 0) ∧ Tendsto (fun k => lg (N k) (Q k l) - κ k) atTop (𝓝 (V l)))
    (hd : ∀ l, i < l → l < j → U l - V l - V (l+1) < U i - V i - V (i+1)) :
    (∀ᶠ k in atTop, Fu (h k) (Q k) i j ≠ 0) ∧
      Tendsto (fun k => lg (N k) (Fu (h k) (Q k) i j)) atTop (𝓝 (U i - V (i+1) + V j)) := by
  have hi := hh i le_rfl hij
  have hqi := hQ i le_rfl hij.le
  have hqi' := hQ (i+1) (by omega) (by omega)
  have hqj := hQ j hij.le le_rfl
  have hr : ∀ l ∈ Finset.Ico (i+1) j, Tendsto (fun k => Yr (h k) (Q k) l / Yr (h k) (Q k) i) atTop (𝓝 0) := by
    intro l hl
    rw [Finset.mem_Ico] at hl
    have a := hh l (by omega) hl.2
    have b := hQ l (by omega) (by omega)
    have c := hQ (l+1) (by omega) (by omega)
    have hlim := ((a.2.sub b.2).sub c.2).sub ((hi.2.sub hqi.2).sub hqi'.2)
    refine tendsto_zero hN (hlim.congr' ?_) (by linarith [hd l (by omega) hl.2])
    filter_upwards [a.1, b.1, c.1, hi.1, hqi.1, hqi'.1] with k h1 h2 h3 h4 h5 h6
    have h23 := mul_ne_zero h2 h3
    have h56 := mul_ne_zero h5 h6
    unfold Yr
    rw [lg_div (div_ne_zero h1 h23) (div_ne_zero h4 h56), lg_div h1 h23, lg_div h4 h56, lg_mul h2 h3, lg_mul h5 h6]
    ring
  have hR : Tendsto (fun k => ∑ l ∈ Finset.Ico (i+1) j, Yr (h k) (Q k) l / Yr (h k) (Q k) i) atTop (𝓝 0) := by
    have h1 := tendsto_finsetSum _ hr
    rwa [Finset.sum_const_zero] at h1
  have e : ∀ᶠ k in atTop, Fu (h k) (Q k) i j =
      h k i * Q k j / Q k (i+1) * (1 + ∑ l ∈ Finset.Ico (i+1) j, Yr (h k) (Q k) l / Yr (h k) (Q k) i) := by
    filter_upwards [hi.1, hqi.1, hqi'.1] with k h4 h5 h6
    have hY : Yr (h k) (Q k) i ≠ 0 := div_ne_zero h4 (mul_ne_zero h5 h6)
    have h7 : 1 + ∑ l ∈ Finset.Ico (i+1) j, Yr (h k) (Q k) l / Yr (h k) (Q k) i =
        (∑ l ∈ Finset.Ico i j, Yr (h k) (Q k) l) / Yr (h k) (Q k) i := by
      rw [sum_first _ hij, add_div, div_self hY, Finset.sum_div]
    rw [h7]
    unfold Fu
    rw [show Yr (h k) (Q k) i = h k i / (Q k i * Q k (i+1)) from rfl]
    field_simp
  have hne := one_add_ne hR
  refine ⟨?_, ?_⟩
  · filter_upwards [e, hne, hi.1, hqj.1, hqi'.1] with k h1 h2 h3 h4 h5
    rw [h1]
    exact mul_ne_zero (div_ne_zero (mul_ne_zero h3 h4) h5) h2
  · have h1 := ((hi.2.add hqj.2).sub hqi'.2).add (lg_one_add hN hR)
    rw [show U i - V (i+1) + V j = U i + V j - V (i+1) + 0 by ring]
    refine h1.congr' ?_
    filter_upwards [e, hne, hi.1, hqj.1, hqi'.1] with k h1 h2 h3 h4 h5
    rw [h1, lg_mul (div_ne_zero (mul_ne_zero h3 h4) h5) h2, lg_div (mul_ne_zero h3 h4) h5, lg_mul h3 h4]
    ring

end XXZ.AnnalsGibbs.TBA.Lim

namespace XXZ.AnnalsGibbs.TBA.Axis.Heights
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
  {M : Model X μ} {Γ : Chars X μ} {h : Heights M Γ}

/-- (5.3) for the string measure in the form needed for F_ij: at the midpoint x + iy of the segment (i,j),
I_{j-i}(x,y) is the difference of V at the heights of Q_j and Q_{i+1}. -/
theorem Pot.value {H : ℕ → X → ℝ} {V : X → ℝ → ℝ} {I : ℕ → X → ℝ → ℝ} (P : h.Pot H V) (hH : ∀ n, BM (H (n+1)))
    (hI : h.Momentum H I)
    {i j : ℕ} (hij : i < j) (x : X) {y : ℝ} (hy : |y| < h.t) :
    I (j-i) x y = V x (y + ((j:ℝ) - i - 1) * h.t) - V x (y + ((i:ℝ) - j + 1) * h.t) := by
  obtain ⟨m, rfl⟩ : ∃ m, j = i + 1 + m := ⟨j - (i+1), by omega⟩
  rcases m with _ | n
  · rw [show i + 1 + 0 - i = 1 by omega, hI.one]
    rw [show ((i + 1 + 0 : ℕ):ℝ) - i - 1 = 0 by push_cast; ring, show (i:ℝ) - ((i+1+0 : ℕ):ℝ) + 1 = 0 by push_cast; ring,
      sub_self]
  · rw [show i + 1 + (n+1) - i = n + 2 by omega, Momentum.eq h hH hI n x hy, ← P.diff n hy x]
    rw [show y + ((i:ℝ) - ((i + 1 + (n+1) : ℕ):ℝ) + 1) * h.t = -(((n+1:ℕ):ℝ) * h.t - y) by push_cast; ring, P.even]
    congr 2
    push_cast; ring

/-- In a segment (i,j) with midpoint x + iy, |y| < t, the edge i is farther from the real axis than the edges l between i and j,
so that its exponent is strictly larger. -/
theorem Pot.first_edge {H T : ℕ → X → ℝ} {V : X → ℝ → ℝ} (P : h.Pot H V) (C : Comp M.S H T) (hev : ∀ x u, h.U x (-u) = h.U x u)
    (hU0 : ∀ x, x ≠ 0 → ContinuousAt (h.U x) 0) (hT : ∀ n x, 0 < T (n+1) x) {x : X} (hx : x ≠ 0) {i l j : ℕ} (hil : i < l)
    (hlj : l < j) {y : ℝ} (hy : |y| < h.t) :
    h.edgeL V x (y - (i+j)*h.t + 2*l*h.t) < h.edgeL V x (y - (i+j)*h.t + 2*i*h.t) := by
  have ht := h.t_pos
  obtain ⟨h1, h2⟩ := abs_lt.1 hy
  have a1 : (i:ℝ) + 1 ≤ l := by exact_mod_cast hil
  have a2 : (l:ℝ) + 1 ≤ j := by exact_mod_cast hlj
  refine edgeL_lt P C hev hU0 hT ?_ ⟨(i:ℤ) - l, Or.inl (by push_cast; ring)⟩ fun h => hx h.2
  have h3 : y - (i+j)*h.t + 2*i*h.t < 0 := by nlinarith
  rw [abs_of_neg h3, abs_lt]
  constructor <;> nlinarith

end XXZ.AnnalsGibbs.TBA.Axis.Heights

namespace XXZ.AnnalsGibbs.TBA.Lim
open Seg Axis
open scoped LogQuad

section Seq
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [LocallyCompactSpace X]
  {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {M : Model X μ} {Γ : Axis.Chars X μ}
  (h : Axis.Heights M Γ)
  {mX : Measure ℝ} [SFinite mX] {pr : ℝ → X} {H T : ℕ → X → ℝ} {V : X → ℝ → ℝ} {I : ℕ → X → ℝ → ℝ}
  {N κ : ℕ → ℝ} {e : ℕ → ℕ → ℂ → ℂ} {Q : ℕ → ℂ → ℂ}

/-- (3.15) at almost every point for a sequence of polynomials whose normalized logarithms converge almost everywhere to the
potential of the string measure. -/
theorem fused_ae (P : h.Pot H V) (C : Comp M.S H T) (hH : ∀ n, BM (H (n+1))) (hI : h.Momentum H I)
    (hev : ∀ x u, h.U x (-u) = h.U x u) (hU0 : ∀ x, x ≠ 0 → ContinuousAt (h.U x) 0) (hT : ∀ n x, 0 < T (n+1) x)
    (h0 : ∀ᵐ p ∂(mX.prod (volume : Measure ℝ)), pr p.1 ≠ 0) (hN : Tendsto N atTop atTop)
    (hE : ∀ l : ℕ, ∀ᵐ p ∂(mX.prod volume), (∀ k, e k l (wL p) ≠ 0) ∧
      Tendsto (fun k => lg (N k) (e k l (wL p))) atTop (𝓝 (h.U (pr p.1) (p.2 + 2*l*h.t))))
    (hQ : ∀ᵐ p ∂(mX.prod volume), (∀ k, Q k (wL p) ≠ 0) ∧
      Tendsto (fun k => lg (N k) (Q k (wL p)) - κ k) atTop (𝓝 (V (pr p.1) p.2))) {i j : ℕ} (hij : i < j) :
    ∀ᵐ p ∂(mX.prod volume), |p.2| < h.t → (∀ᶠ k in atTop, fused (e k) (Q k) h.t i j (wL (p.1, p.2 - (i+j)*h.t)) ≠ 0) ∧
      Tendsto (fun k => lg (N k) (fused (e k) (Q k) h.t i j (wL (p.1, p.2 - (i+j)*h.t)))) atTop
        (𝓝 (h.U (pr p.1) (p.2 + ((i:ℝ) - j)*h.t) + I (j-i) (pr p.1) p.2)) := by
  have hE' := ae_all_iff.2 fun l : ℕ => ae_shift (hE l) (-((i+j)*h.t))
  have hQ' := ae_all_iff.2 fun l : ℕ => ae_shift hQ (-((i+j)*h.t) + (2*(l:ℝ)-1)*h.t)
  filter_upwards [h0, hE', hQ'] with p hp hEp hQp hy
  have key := lg_dominant (h := fun k l => e k l (wL (p.1, p.2 - (i+j)*h.t)))
    (Q := fun k l => Q k (wL (p.1, p.2 - (i+j)*h.t) + ((2*(l:ℝ) - 1) * h.t : ℝ) * Complex.I)) (κ := κ)
    (U := fun l => h.U (pr p.1) (p.2 - (i+j)*h.t + 2*l*h.t))
    (V := fun l => V (pr p.1) (p.2 - (i+j)*h.t + (2*(l:ℝ) - 1)*h.t)) hN hij
    (fun l _ _ => ⟨Eventually.of_forall (hEp l).1, (hEp l).2⟩)
    (fun l _ _ => by
      simp only [wL_add]
      have h1 := hQp l
      rw [← add_assoc] at h1
      exact ⟨Eventually.of_forall h1.1, h1.2⟩)
    (fun l h1 h2 => by
      have h3 := P.first_edge C hev hU0 hT hp h1 h2 hy
      unfold Heights.edgeL at h3
      push_cast
      convert h3 using 1 <;> ring_nf)
  refine ⟨key.1, ?_⟩
  have e1 : h.U (pr p.1) (p.2 + ((i:ℝ) - j)*h.t) + I (j-i) (pr p.1) p.2 =
      h.U (pr p.1) (p.2 - (i+j)*h.t + 2*i*h.t) - V (pr p.1) (p.2 - (i+j)*h.t + (2*((i+1:ℕ):ℝ) - 1)*h.t) +
        V (pr p.1) (p.2 - (i+j)*h.t + (2*(j:ℝ) - 1)*h.t) := by
    rw [P.value hH hI hij (pr p.1) hy]
    push_cast
    ring_nf
  rw [e1]
  exact key.2

/-- For the string measure the failure set of (3.15) is measurable. -/
theorem fail_meas (P : h.Pot H V) (hH : ∀ n, BM (H (n+1))) (hI : h.Momentum H I) (hpr : Measurable pr)
    (hU : Measurable fun q : X × ℝ => h.U q.1 q.2) {e : ℕ → ℂ → ℂ} {Q : ℂ → ℂ} (he : ∀ l, Measurable (e l)) (hQ : Measurable Q)
    {i j : ℕ} (hij : i < j) {K : Set (ℝ × ℝ)} (hK : MeasurableSet K) (hKt : ∀ p ∈ K, |p.2| < h.t) (N ε : ℝ) :
    MeasurableSet (Fail h I pr N (fused e Q h.t) i j K ε) := by
  let F : ℝ × ℝ → ℂ := fun p => fused e Q h.t i j (wL (p.1, p.2 - (i+j)*h.t))
  let G : ℝ × ℝ → ℝ := fun p => h.U (pr p.1) (p.2 + ((i:ℝ) - j)*h.t) +
    (V (pr p.1) (p.2 + ((j:ℝ) - i - 1)*h.t) - V (pr p.1) (p.2 + ((i:ℝ) - j + 1)*h.t))
  have hwL : Measurable wL := by unfold wL; fun_prop
  have hF : Measurable F := by
    have h1 : Measurable (fused e Q h.t i j) :=
      Ang.XiP.Fu_meas he (q := fun (l:ℕ) w => Q (w + ((2*(l:ℝ) - 1) * h.t : ℝ) * Complex.I)) (fun l => hQ.comp (by fun_prop)) i j
    exact (h1.comp hwL).comp (by fun_prop)
  have hs : ∀ c : ℝ, Measurable fun p : ℝ × ℝ => (pr p.1, p.2 + c) := fun c =>
    (hpr.comp measurable_fst).prodMk (measurable_snd.add_const c)
  have hG : Measurable G := (hU.comp (hs _)).add ((P.cont.measurable.comp (hs _)).sub (P.cont.measurable.comp (hs _)))
  have e1 : Fail h I pr N (fused e Q h.t) i j K ε = K ∩ ((F ⁻¹' {0})ᶜ ∩ {p | |lg N (F p) - G p| < ε})ᶜ := by
    ext p
    refine and_congr_right fun hp => ?_
    change ¬ _ ↔ ¬ _
    rw [P.value hH hI hij (pr p.1) (hKt p hp)]
    exact Iff.rfl
  have hlg : Measurable fun p => lg N (F p) := (Real.measurable_log.comp hF.norm).div_const N
  rw [e1]
  exact hK.inter ((hF (measurableSet_singleton 0)).compl.inter (measurableSet_lt (hlg.sub hG).norm measurable_const)).compl

/-- Measurable subsets S_k of a set of finite measure, which almost every point of it leaves, have measures tending to zero. -/
theorem vol_zero' {Y : Type*} [MeasurableSpace Y] {lam : Measure Y} {K : Set Y} (hK : MeasurableSet K) (hf : lam K ≠ ⊤)
    {S : ℕ → Set Y} (hS : ∀ k, MeasurableSet (S k)) (hSK : ∀ k, S k ⊆ K) (h : ∀ᵐ p ∂lam, p ∈ K → ∀ᶠ k in atTop, p ∉ S k) :
    Tendsto (fun k => lam (S k)) atTop (𝓝 0) := by
  have h1 := tendsto_measure_of_ae_tendsto_indicator (μ := lam) atTop MeasurableSet.empty hS
    hK hf (Eventually.of_forall hSK) (h.mono fun p hp => by
      by_cases hpK : p ∈ K
      · exact (hp hpK).mono fun k hk => ⟨fun h => absurd h hk, fun h => absurd h (notMem_empty p)⟩
      · exact Eventually.of_forall fun k => ⟨fun h => absurd (hSK k h) hpK, fun h => absurd h (notMem_empty p)⟩)
  rwa [measure_empty] at h1

/-- (3.15) in measure for the product of the law and area, from the convergence of the potentials almost everywhere along
subsequences of all choices of samples with summable errors. -/
theorem limitAB_of_seq [IsFiniteMeasureOnCompacts (mX.prod (volume : Measure ℝ))]
    {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] (Pr : ∀ L, Measure (Ω L))
    [∀ L, IsProbabilityMeasure (Pr L)]
    (P : h.Pot H V) (C : Comp M.S H T) (hH : ∀ n, BM (H (n+1))) (hI : h.Momentum H I)
    (hev : ∀ x u, h.U x (-u) = h.U x u) (hU0 : ∀ x, x ≠ 0 → ContinuousAt (h.U x) 0) (hT : ∀ n x, 0 < T (n+1) x)
    (hpr : Measurable pr) (hU : Measurable fun q : X × ℝ => h.U q.1 q.2)
    (h0 : ∀ᵐ p ∂(mX.prod (volume : Measure ℝ)), pr p.1 ≠ 0) (hN : Tendsto N atTop atTop) (hem : ∀ k l, Measurable (e k l))
    (hE : ∀ l : ℕ, ∀ᵐ p ∂(mX.prod volume), (∀ k, e k l (wL p) ≠ 0) ∧
      Tendsto (fun k => lg (N k) (e k l (wL p))) atTop (𝓝 (h.U (pr p.1) (p.2 + 2*l*h.t))))
    {Q : ∀ L, Ω L → ℂ → ℂ} (hQm : ∀ L ω, Measurable (Q L ω)) {κ : ∀ L, Ω L → ℝ}
    {ι : Type*} [Countable ι] [Nonempty ι] {a : ι → ∀ L, Ω L → ℝ≥0∞}
    (ha : ∀ i, Tendsto (fun L => ∫⁻ ω, a i L ω ∂Pr L) atTop (𝓝 0))
    (hf : ∀ i L ω, a i L ω ≠ ⊤)
    (hcomp : ∀ (φ : ℕ → ℕ) (ω : ∀ k, Ω (φ k)), StrictMono φ → (∀ i, ∑' k, a i (φ k) (ω k) ≠ ⊤) → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ᵐ p ∂(mX.prod volume), (∀ k, Q (φ (ψ k)) (ω (ψ k)) (wL p) ≠ 0) ∧
        Tendsto (fun k => lg (N (φ (ψ k))) (Q (φ (ψ k)) (ω (ψ k)) (wL p)) - κ (φ (ψ k)) (ω (ψ k))) atTop (𝓝 (V (pr p.1) p.2))) :
    LimitAB h Pr I pr mX N fun L ω => fused (e L) (Q L ω) h.t := by
  intro i j hij K hK hKt ε hε
  refine Ang.XiP.mean_zero Pr (C := (mX.prod volume) K) hK.measure_lt_top.ne (fun L ω => measure_mono fun p hp => hp.1)
    fun δ hδ => ?_
  refine prob_core' Pr ha hf (B := fun L => {ω | δ ≤ (mX.prod volume) (Fail h I pr (N L) (fused (e L) (Q L ω) h.t) i j K ε)})
    fun φ ω hφ hs => ?_
  obtain ⟨ψ, hψ, h1⟩ := hcomp φ ω hφ hs
  have hφψ := (hφ.comp hψ).tendsto_atTop
  have h2 := fused_ae h (N := fun k => N (φ (ψ k))) (κ := fun k => κ (φ (ψ k)) (ω (ψ k))) (e := fun k => e (φ (ψ k)))
    (Q := fun k => Q (φ (ψ k)) (ω (ψ k))) P C hH hI hev hU0 hT h0 (hN.comp hφψ)
    (fun l => (hE l).mono fun p hp => ⟨fun k => hp.1 _, hp.2.comp hφψ⟩) h1 hij
  have h3 := vol_zero' (lam := mX.prod volume)
    (S := fun k => Fail h I pr (N (φ (ψ k))) (fused (e (φ (ψ k))) (Q (φ (ψ k)) (ω (ψ k))) h.t) i j K ε)
    hK.measurableSet hK.measure_lt_top.ne (fun k => fail_meas h P hH hI hpr hU (hem _) (hQm _ _) hij hK.measurableSet hKt _ _)
    (fun k p hp => hp.1) (h2.mono fun p hp hpK => by
      obtain ⟨h4, h5⟩ := hp (hKt p hpK)
      filter_upwards [h4, (Metric.tendsto_nhds.1 h5) ε hε] with k h6 h7 h8
      rw [Real.dist_eq] at h7
      exact h8.2 ⟨h6, h7⟩)
  obtain ⟨k, hk⟩ := (h3.eventually (gt_mem_nhds hδ)).exists
  exact ⟨ψ k, not_le.2 hk⟩

end Seq

/-! ### Weak convergence in probability -/
section Weak
variable {E : Type*} [TopologicalSpace E] [CompactSpace E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace.SeparableSpace C(E, ℝ)]

/-- Weak convergence of bounded measures on a compact space can be tested on a dense sequence of functions. -/
theorem tendsto_of_dense {m : ℕ → FiniteMeasure E} {m₀ : FiniteMeasure E} {g : ℕ → C(E, ℝ)} (hg : DenseRange g)
    (h1 : Tendsto (fun k => (m k : Measure E).real univ) atTop (𝓝 ((m₀ : Measure E).real univ)))
    (h : ∀ i, Tendsto (fun k => ∫ x, g i x ∂(m k : Measure E)) atTop (𝓝 (∫ x, g i x ∂(m₀ : Measure E)))) :
    Tendsto m atTop (𝓝 m₀) := by
  rw [FiniteMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  obtain ⟨C, hC⟩ := h1.bddAbove_range
  have hC' : ∀ k, (m k : Measure E).real univ ≤ C := fun k => hC (mem_range_self k)
  have hC0 : (m₀ : Measure E).real univ ≤ C := le_of_tendsto h1 (Eventually.of_forall hC')
  have hCn : 0 ≤ C := measureReal_nonneg.trans hC0
  have hint : ∀ (ρ : Measure E) [IsFiniteMeasure ρ] (u : C(E, ℝ)), Integrable u ρ := fun ρ _ u =>
    (BoundedContinuousFunction.mkOfCompact u).integrable ρ
  have hdiff : ∀ (ρ : Measure E) [IsFiniteMeasure ρ], ρ.real univ ≤ C →
      ∀ u v : C(E, ℝ), |∫ x, u x ∂ρ - ∫ x, v x ∂ρ| ≤ dist u v * C := by
    intro ρ _ hρ u v
    rw [← integral_sub (hint ρ u) (hint ρ v)]
    have h2 : ∀ᵐ x ∂ρ, ‖u x - v x‖ ≤ dist u v := Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, ← Real.dist_eq]
      exact ContinuousMap.dist_apply_le_dist x
    exact (norm_integral_le_of_norm_le_const h2).trans (mul_le_mul_of_nonneg_left hρ dist_nonneg)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨i, hi⟩ := hg.exists_dist_lt (⟨f, f.continuous⟩ : C(E, ℝ)) (show 0 < ε / (4 * (C + 1)) by positivity)
  have hsm : dist (⟨f, f.continuous⟩ : C(E, ℝ)) (g i) * C ≤ ε/4 := by
    calc _ ≤ ε / (4 * (C + 1)) * C := by gcongr
      _ ≤ ε / (4 * (C + 1)) * (C + 1) := by gcongr; linarith
      _ = ε/4 := by field_simp
  obtain ⟨k₀, hk₀⟩ := Metric.tendsto_atTop.1 (h i) (ε/4) (by linarith)
  refine ⟨k₀, fun k hk => ?_⟩
  have a1 := (hdiff (m k) (hC' k) ⟨f, f.continuous⟩ (g i)).trans hsm
  have a2 := (hdiff m₀ hC0 ⟨f, f.continuous⟩ (g i)).trans hsm
  have a3 := hk₀ k hk
  rw [Real.dist_eq] at a3 ⊢
  change |∫ x, f x ∂(m k : Measure E) - ∫ x, g i x ∂(m k : Measure E)| ≤ _ at a1
  change |∫ x, f x ∂(m₀ : Measure E) - ∫ x, g i x ∂(m₀ : Measure E)| ≤ _ at a2
  rw [abs_le] at a1 a2
  rw [abs_lt] at a3 ⊢
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

/-- Weak convergence in probability, expressed by countably many errors: choices of samples with summable errors converge. -/
theorem weak_errors {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L))
    [∀ L, IsProbabilityMeasure (P L)] {m : ∀ L, Ω L → FiniteMeasure E} {m₀ : FiniteMeasure E}
    (hw : ∀ (f : C(E, ℝ)) (ε : ℝ), 0 < ε →
      Tendsto (fun L => P L {ω | ε ≤ |∫ p, f p ∂(m L ω : Measure E) - ∫ p, f p ∂(m₀ : Measure E)|}) atTop (𝓝 0)) :
    ∃ a : ℕ × ℕ → ∀ L, Ω L → ℝ≥0∞, (∀ i, Tendsto (fun L => ∫⁻ ω, a i L ω ∂P L) atTop (𝓝 0)) ∧ (∀ i L ω, a i L ω ≠ ⊤) ∧
      ∀ (φ : ℕ → ℕ) (ω : ∀ k, Ω (φ k)), (∀ i, ∑' k, a i (φ k) (ω k) ≠ ⊤) → Tendsto (fun k => m (φ k) (ω k)) atTop (𝓝 m₀) := by
  classical
  let g : ℕ → C(E, ℝ) := fun i => Nat.casesOn i 1 fun j => TopologicalSpace.denseSeq C(E, ℝ) j
  have hg : DenseRange fun j => g (j+1) := TopologicalSpace.denseRange_denseSeq C(E, ℝ)
  refine ⟨fun s L ω => {ω | 1/((s.2:ℝ)+1) ≤ |∫ p, g s.1 p ∂(m L ω : Measure E) - ∫ p, g s.1 p ∂(m₀ : Measure E)|}.indicator 1 ω,
    fun s => ?_, fun s L ω => ?_, fun φ ω hs => ?_⟩
  · refine (hw (g s.1) (1/((s.2:ℝ)+1)) (by positivity)).congr fun L => ?_
    rw [lintegral_indicator_one (MeasurableSet.of_discrete)]
  · by_cases hω : ω ∈ {ω | 1/((s.2:ℝ)+1) ≤ |∫ p, g s.1 p ∂(m L ω : Measure E) - ∫ p, g s.1 p ∂(m₀ : Measure E)|}
    · beta_reduce; rw [indicator_of_mem hω]; simp
    · beta_reduce; rw [indicator_of_notMem hω]; simp
  · have key : ∀ i, Tendsto (fun k => ∫ p, g i p ∂(m (φ k) (ω k) : Measure E)) atTop (𝓝 (∫ p, g i p ∂(m₀ : Measure E))) := by
      intro i
      rw [Metric.tendsto_atTop']
      intro ε hε
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      have h1 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top (hs (i, n))
      obtain ⟨k₀, h3⟩ := eventually_atTop.1 (h1.eventually (gt_mem_nhds (zero_lt_one : (0:ℝ≥0∞) < 1)))
      refine ⟨k₀, fun k hk => ?_⟩
      have h4 := h3 k (by omega)
      rw [Real.dist_eq]
      refine lt_trans (not_le.1 fun h5 => ?_) hn
      beta_reduce at h4
      rw [indicator_of_mem (by exact h5)] at h4
      exact lt_irrefl _ h4
    refine tendsto_of_dense hg ?_ fun i => key (i+1)
    have h1 := key 0
    have e : ∀ (ρ : Measure E) [IsFiniteMeasure ρ], ∫ p, g 0 p ∂ρ = ρ.real univ := fun ρ _ => by
      change ∫ p, (1:ℝ) ∂ρ = _
      rw [integral_const, smul_eq_mul, mul_one]
    rw [e] at h1
    exact h1.congr fun k => e _

end Weak

/-- The part of the edge factors (eq:edge) that does not depend on the length is a measurable function of w. -/
theorem Ends.c₀_meas (e : Ends) {s c : ℂ → ℂ} (η : ℂ) (hs : Differentiable ℂ s) (hc : Differentiable ℂ c) (l : ℕ) :
    Measurable (e.c₀ s c η l) := by
  cases e with
  | per tw h => exact measurable_const
  | op gm gp =>
    have hB := (BEnd_diff η gm gp hs hc).continuous.measurable
    have h1 : Measurable (rEnd s c η gm gp l) :=
      Finset.measurable_fun_prod _ fun i _ => (hB.comp (by fun_prop)).div (hB.comp (by fun_prop))
    exact (h1.mul (hs.continuous.measurable.comp (by fun_prop))).div (hB.comp (by fun_prop))

/-! ### Δ = 1 -/

theorem Qline_meas {n : ℕ} (r : Fin n → OnePoint ℂ) : Measurable (Qline r) := by
  have h : ∀ i, Measurable fun w : ℂ => (r i).elim 1 fun w' => (w - w') / 2 := fun i => by
    generalize r i = p
    induction p using OnePoint.rec with
    | infty => simp only [OnePoint.elim_infty]; exact measurable_const
    | coe w' => simp only [OnePoint.elim_some]; fun_prop
  exact Finset.measurable_fun_prod _ fun i _ => h i

/-- (5.2) at Δ = 1 almost everywhere along a subsequence. -/
theorem line_pot_ae {m : ℕ → FiniteMeasure (OnePoint ℂ)} {m₀ : FiniteMeasure (OnePoint ℂ)} (h : Tendsto m atTop (𝓝 m₀)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ᵐ p : ℝ × ℝ, Tendsto (fun k => VL (m (ψ k)) p.1 p.2) atTop (𝓝 (VL m₀ p.1 p.2)) := by
  obtain ⟨ψ, hψ, h4⟩ := ae_subseq (lam := fun i : ℕ => box i) (g := fun k (p : ℝ × ℝ) => VL (m k : Measure (OnePoint ℂ)) p.1 p.2)
    (g₀ := fun p : ℝ × ℝ => VL (m₀ : Measure (OnePoint ℂ)) p.1 p.2) (fun k => VL_meas _) (VL_meas _) (fun i => pot_line h (i:ℝ))
  refine ⟨ψ, hψ, ?_⟩
  have h5 : ∀ i : ℕ, ∀ᵐ p : ℝ × ℝ, p ∈ (Icc (-(i:ℝ)) i ×ˢ Icc (-(i:ℝ)) i : Set (ℝ × ℝ)) →
      Tendsto (fun k => VL (m (ψ k)) p.1 p.2) atTop (𝓝 (VL m₀ p.1 p.2)) := fun i => by
    have h6 := h4 i
    unfold box at h6
    rw [Measure.prod_restrict] at h6
    exact (ae_restrict_iff' (measurableSet_Icc.prod measurableSet_Icc)).1 h6
  filter_upwards [ae_all_iff.2 h5] with p hp
  obtain ⟨i, hi⟩ := exists_nat_ge (max |p.1| |p.2|)
  exact hp i ⟨abs_le.1 ((le_max_left _ _).trans hi), abs_le.1 ((le_max_right _ _).trans hi)⟩

/-- The string measure is finite. -/
theorem target_finite {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [LocallyCompactSpace X]
    {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {M : Model X μ} {H T : ℕ → X → ℝ}
    {Y : Type*} [MeasurableSpace Y] (C : Competitor μ M.S.s H T) (t : ℝ) {pt : X → ℝ → Y}
    (hp : Measurable fun p : X × ℝ => pt p.1 p.2) :
    IsFiniteMeasure (target μ t (fun j x => T j x - H j x) pt) := by
  have D := Densities.of_competitor C
  haveI := strM_finite (t := t) D.intρ D.nonneg D.summ
  rw [← strM_map t _ hp]
  infer_instance

/-- **The converse of (1.6) at Δ = 1.**  Let l, T be the solution of (4.2)–(4.4), H = q T, ρ = T - H, and let I satisfy (4.14).
If μ_L = N_L⁻¹ Σ_i δ_{w_i} converges weakly on the sphere, in probability, to the string measure
Σ_j Σ_k (x ↦ x + iθ_{j,k})_*(ρ_j dx), then the fused sums (eq:finite) with the edge factors c_l φ^{N_L} satisfy (3.15) in
measure. -/
theorem limitAB_isotropic {b z : ℝ} {l T : ℕ → ℝ → ℝ}
    (hl : NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z l)
    (hT : LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l j x)) T)
    {I : ℕ → ℝ → ℝ → ℝ} (hI : lineHeights.Momentum (holes l T) I)
    {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L))
    [∀ L, IsProbabilityMeasure (P L)] {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → OnePoint ℂ)
    {c : ℕ → ℕ → ℂ → ℂ} (hcm : ∀ L l, Measurable (c L l))
    (hc : ∀ l, ∀ᵐ p : ℝ × ℝ, (∀ L, c L l (wL p) ≠ 0) ∧ Tendsto (fun L => lg (N L) (c L l (wL p))) atTop (𝓝 0))
    (hw : ∀ (f : C(OnePoint ℂ, ℝ)) (ε : ℝ), 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |∫ p, f p ∂(rootM (N L) (r L ω)) -
      ∫ p, f p ∂(target volume 1 (fun j x => T j x - holes l T j x) (fun x v => (((x:ℂ) + v * Complex.I : ℂ) : OnePoint ℂ)))|})
        atTop (𝓝 0)) :
    LimitAB lineHeights P I id volume (fun L => (N L : ℝ)) fun L ω =>
      fused (fun l w => c L l w * ((w + 2 * l * Complex.I) / 2) ^ N L) (Qline (r L ω)) 1 := by
  have hs : lineModel.S.s = fun x => 1 / (4 * Real.cosh (π * x / 2)) := funext sLine_one
  rw [← hs] at hl hT
  have hd := holes_data lineModel hl hT
  have hP := pot_isotropic hl hT
  have C := comp_solution lineModel hl hT
  obtain ⟨-, hp, -, -⟩ := string_data hl hT
  have ht : lineHeights.t = 1 := rfl
  have hpt : Measurable (fun p : ℝ × ℝ => (((p.1 : ℂ) + p.2 * Complex.I : ℂ) : OnePoint ℂ)) :=
    OnePoint.continuous_coe.measurable.comp (by fun_prop)
  haveI hfin := target_finite (equilibrium_competitor lineModel hl hT) 1
    (pt := fun x v => (((x:ℂ) + v * Complex.I : ℂ) : OnePoint ℂ)) hpt
  obtain ⟨a, ha, hf, hconv⟩ := weak_errors P (m := fun L ω => (⟨rootM (N L) (r L ω), inferInstance⟩ : FiniteMeasure (OnePoint ℂ)))
    (m₀ := ⟨_, hfin⟩) hw
  refine limitAB_of_seq (M := lineModel) (Γ := lineChars) (mX := (volume : Measure ℝ)) (pr := id) (N := fun L => (N L : ℝ))
    (e := fun L l w => c L l w * ((w + 2 * l * Complex.I) / 2) ^ N L) (Q := fun L ω => Qline (r L ω))
    (κ := fun L ω => κline (N L) (r L ω))
    lineHeights P hP C hd.1 hI ULine_even (fun x hx => ULine_cont0 hx) hp measurable_id ?_
    (Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume 0)) (tendsto_natCast_atTop_atTop.comp hN)
    (fun L l => (hcm L l).mul (by fun_prop)) (fun k => ?_) (fun L ω => Qline_meas _) ha hf (fun φ ω hφ hsum => ?_)
  · change Measurable fun q : ℝ × ℝ => ULine q.1 q.2
    unfold ULine
    fun_prop
  · have h1 : ∀ᵐ p ∂((volume : Measure ℝ).prod (volume : Measure ℝ)), p.2 ≠ -(2 * (k:ℝ)) :=
      Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume _)
    filter_upwards [hc k, h1] with p hp hp1
    have h2 : (wL p + 2 * k * Complex.I) / 2 ≠ 0 := by
      refine div_ne_zero (fun h3 => hp1 ?_) two_ne_zero
      have h4 := congrArg Complex.im h3
      simp [wL] at h4
      linarith
    have h3 := edge_lim hN h2 hp.1 hp.2
    refine ⟨h3.1, ?_⟩
    have e : lineHeights.U (id p.1) (p.2 + 2 * k * lineHeights.t) = Real.log ‖(wL p + 2 * k * Complex.I) / 2‖ := by
      rw [ht]
      change ULine p.1 (p.2 + 2 * k * 1) = _
      unfold ULine wL
      congr 3
      push_cast; ring
    rw [e]
    exact h3.2
  · obtain ⟨ψ, hψ, h1⟩ := line_pot_ae (hconv φ ω hsum)
    have h2 : ∀ᵐ p ∂((volume : Measure ℝ).prod (volume : Measure ℝ)), ∀ k, ∀ i,
        p.2 ≠ (r (φ (ψ k)) (ω (ψ k)) i).elim 0 Complex.im :=
      ae_all_iff.2 fun k => ae_not_root (mX := (volume : Measure ℝ)) fun i => (r (φ (ψ k)) (ω (ψ k)) i).elim 0 Complex.im
    refine ⟨ψ, hψ, ?_⟩
    filter_upwards [h1, h2] with p h3 h4
    have h5 := fun k => Qline_lg (N (φ (ψ k))) (r (φ (ψ k)) (ω (ψ k))) (w := wL p) fun i h6 => h4 k i (by rw [h6]; simp [wL])
    refine ⟨fun k => (h5 k).1, h3.congr fun k => ?_⟩
    rw [(h5 k).2, add_sub_cancel_right]
    rfl

/-! ### Δ > 1 -/

theorem Qcirc_meas {n : ℕ} (r : Fin n → ℂ ⊕ Bool) : Measurable (Qcirc r) := by
  have h : ∀ i, Measurable fun w => facC w (r i) := fun i => by
    rcases r i with w' | b
    · change Measurable fun w : ℂ => Complex.sin ((w - w')/2)
      fun_prop
    · change Measurable fun w : ℂ => Complex.exp (cond b 1 (-1) * (Complex.I * w / 2))
      fun_prop
  exact Finset.measurable_fun_prod _ fun i _ => h i

/-- (5.2) for Δ > 1 almost everywhere along a subsequence. -/
theorem circ_pot_ae {m : ℕ → Measure Cyl} [∀ k, IsFiniteMeasure (m k)] {m₀ : Measure Cyl} [IsFiniteMeasure m₀]
    (h : Tendsto (fun k => sph (m k)) atTop (𝓝 (sph m₀))) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∀ᵐ q ∂((volume : Measure Circ).prod (volume : Measure ℝ)),
        Tendsto (fun k => VC (m (ψ k)) q.1 q.2) atTop (𝓝 (VC m₀ q.1 q.2)) := by
  have hmeas : ∀ (ρ : Measure Cyl) [IsFiniteMeasure ρ], Measurable fun q : Circ × ℝ => ∫ c, kC0 q c ∂ρ := fun ρ _ =>
    meas_pot (k := kC0) (kC_meas LogQuad.measurable_ker) ρ
  have h5 : ∀ i : ℕ, Tendsto (fun k => ∫⁻ q, ENNReal.ofReal |∫ c, kC0 q c ∂(m k) - ∫ c, kC0 q c ∂m₀| ∂(boxC i))
      atTop (𝓝 0) := fun i => by
    refine (pot_circ h (i:ℝ)).congr fun k => lintegral_congr_ae ?_
    filter_upwards [VC_ae (m k) i, VC_ae m₀ i] with q a1 a2
    rw [a1, a2]
  obtain ⟨ψ, hψ, h6⟩ := ae_subseq (lam := fun i : ℕ => boxC i) (g := fun k (q : Circ × ℝ) => ∫ c, kC0 q c ∂(m k))
    (g₀ := fun q : Circ × ℝ => ∫ c, kC0 q c ∂m₀) (fun k => hmeas _) (hmeas _) h5
  refine ⟨ψ, hψ, ?_⟩
  have h7 : ∀ i : ℕ, ∀ᵐ q ∂((volume : Measure Circ).prod (volume : Measure ℝ)), q ∈ (univ ×ˢ Icc (-(i:ℝ)) i : Set (Circ × ℝ)) →
      Tendsto (fun k => VC (m (ψ k)) q.1 q.2) atTop (𝓝 (VC m₀ q.1 q.2)) := fun i => by
    have h8 : ∀ᵐ q ∂(boxC i), Tendsto (fun k => VC (m (ψ k)) q.1 q.2) atTop (𝓝 (VC m₀ q.1 q.2)) := by
      filter_upwards [h6 i, ae_all_iff.2 fun k => VC_ae (m (ψ k)) i, VC_ae m₀ i] with q a1 a2 a3
      rw [a3]
      exact a1.congr fun k => (a2 k).symm
    rw [boxC_eq] at h8
    exact (ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Icc)).1 h8
  filter_upwards [ae_all_iff.2 h7] with q hq
  obtain ⟨i, hi⟩ := exists_nat_ge |q.2|
  exact hq i ⟨mem_univ _, abs_le.1 hi⟩

/-- The converse of (1.6) for Δ > 1, for area on ℝ × ℝ and for its restriction to one period: the real part of w is distributed
according to a measure mX ≪ dx whose image on ℝ/2πℤ is absolutely continuous. -/
theorem limitAB_circle {mX : Measure ℝ} [SFinite mX] [IsFiniteMeasureOnCompacts (mX.prod (volume : Measure ℝ))]
    (hX : mX ≪ volume) (hq : QuasiMeasurePreserving (fun x : ℝ => (x : Circ)) mX volume)
    {Δ : ℝ} (hΔ : 1 < Δ) {b z : ℝ} {l T : ℕ → Circ → ℝ}
    (hl : NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z l)
    (hT : LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l j x)) T)
    {I : ℕ → Circ → ℝ → ℝ} (hI : (circHeights Δ hΔ).Momentum (holes l T) I)
    {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L))
    [∀ L, IsProbabilityMeasure (P L)] {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    {c : ℕ → ℕ → ℂ → ℂ} (hcm : ∀ L l, Measurable (c L l))
    (hc : ∀ l, ∀ᵐ p : ℝ × ℝ, (∀ L, c L l (wL p) ≠ 0) ∧ Tendsto (fun L => lg (N L) (c L l (wL p))) atTop (𝓝 0))
    (hw : ∀ (f : C(OnePoint ℂ, ℝ)) (ε : ℝ), 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |∫ q, f (zeta q) ∂(rootM (N L) (cyl ∘ r L ω)) -
      ∫ q, f (zeta q) ∂(target volume (Real.arcosh Δ) (fun j x => T j x - holes l T j x) (fun x v => (Sum.inl (x, v) : Cyl)))|})
        atTop (𝓝 0)) :
    LimitAB (circHeights Δ hΔ) P I (fun x : ℝ => (x : Circ)) mX (fun L => (N L : ℝ)) fun L ω =>
      fused (fun l w => c L l w * Complex.sin ((w + 2 * l * Real.arcosh Δ * Complex.I) / 2) ^ N L) (Qcirc (r L ω))
        (Real.arcosh Δ) := by
  have hd := holes_data (circleModel Δ hΔ) hl hT
  have hP := pot_easyAxis hΔ hl hT
  have C := comp_solution (circleModel Δ hΔ) hl hT
  obtain ⟨-, hp, -, -⟩ := string_data (M := circleModel Δ hΔ) hl hT
  have ht : (circHeights Δ hΔ).t = Real.arcosh Δ := rfl
  have hpt : Measurable (fun p : Circ × ℝ => (Sum.inl (p.1, p.2) : Cyl)) := measurable_inl
  haveI hfin := target_finite (equilibrium_competitor (circleModel Δ hΔ) hl hT) (Real.arcosh Δ)
    (pt := fun x v => (Sum.inl (x, v) : Cyl)) hpt
  have hz : ∀ (ρ : Measure Cyl) [IsFiniteMeasure ρ] (f : C(OnePoint ℂ, ℝ)),
      ∫ p, f p ∂(sph ρ : Measure (OnePoint ℂ)) = ∫ q, f (zeta q) ∂ρ :=
    fun ρ _ f => integral_map zeta_meas.aemeasurable f.continuous.aestronglyMeasurable
  obtain ⟨a, ha, hf, hconv⟩ := weak_errors P (m := fun L ω => sph (rootM (N L) (cyl ∘ r L ω)))
    (m₀ := sph (target volume (Real.arcosh Δ) (fun j x => T j x - holes l T j x) (fun x v => (Sum.inl (x, v) : Cyl))))
    (by simp only [hz]; exact hw)
  refine limitAB_of_seq (M := circleModel Δ hΔ) (Γ := circChars) (mX := mX)
    (pr := fun x : ℝ => (x : Circ))
    (N := fun L => (N L : ℝ)) (e := fun L l w => c L l w * Complex.sin ((w + 2 * l * Real.arcosh Δ * Complex.I) / 2) ^ N L)
    (Q := fun L ω => Qcirc (r L ω)) (κ := fun L ω => κcirc (N L) (r L ω))
    (circHeights Δ hΔ) P hP C hd.1 hI UCirc_even (fun x hx => UCirc_cont0 hx) hp (AddCircle.continuous_mk' _).measurable
    meas_UCirc₂ ?_
    (tendsto_natCast_atTop_atTop.comp hN) (fun L l => (hcm L l).mul (by fun_prop)) (fun k => ?_) (fun L ω => Qcirc_meas _) ha hf
    (fun φ ω hφ hsum => ?_)
  · have h1 : ∀ᵐ x ∂mX, ∀ m : ℤ, x ≠ m • (2*π) := hX.ae_le (ae_all_iff.2 fun m => Measure.ae_ne _ _)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1] with p hp h2
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (2*π)).1 h2
    exact hp m hm.symm
  · have h1 : ∀ᵐ p ∂(mX.prod (volume : Measure ℝ)), p.2 ≠ -(2 * (k:ℝ) * Real.arcosh Δ) :=
      Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume _)
    have h0 : ∀ᵐ p ∂(mX.prod (volume : Measure ℝ)), (∀ L, c L k (wL p) ≠ 0) ∧
        Tendsto (fun L => lg (N L) (c L k (wL p))) atTop (𝓝 0) := by
      have h2 : (mX.prod (volume : Measure ℝ)) ≪ (volume : Measure (ℝ × ℝ)) :=
        Measure.AbsolutelyContinuous.prod hX Measure.AbsolutelyContinuous.rfl
      exact h2.ae_le (hc k)
    filter_upwards [h0, h1] with p hp hp1
    have h2 : facC (wL p) (.inl (-(2 * k * Real.arcosh Δ * Complex.I))) =
        Complex.sin ((wL p + 2 * k * Real.arcosh Δ * Complex.I) / 2) := by
      change Complex.sin _ = _
      rw [sub_neg_eq_add]
    have h3 := facC_log (p := p) (c := .inl (-(2 * k * Real.arcosh Δ * Complex.I))) (by simpa using hp1)
    rw [h2] at h3
    have h4 := edge_lim hN h3.1 hp.1 hp.2
    refine ⟨h4.1, ?_⟩
    have e : (circHeights Δ hΔ).U (p.1 : Circ) (p.2 + 2 * k * (circHeights Δ hΔ).t) =
        Real.log ‖Complex.sin ((wL p + 2 * k * Real.arcosh Δ * Complex.I) / 2)‖ := by
      rw [ht]
      change UCirc (p.1 : Circ) (p.2 + 2 * k * Real.arcosh Δ) = _
      rw [UCirc_coe]
      unfold USin wL
      congr 4
      push_cast; ring
    rw [e]
    exact h4.2
  · obtain ⟨ψ, hψ, h1⟩ := circ_pot_ae (hconv φ ω hsum)
    have h1' := (hq.prodMap (QuasiMeasurePreserving.id (volume : Measure ℝ))).ae h1
    have h2 : ∀ᵐ p ∂(mX.prod (volume : Measure ℝ)), ∀ k, ∀ i,
        p.2 ≠ Sum.elim Complex.im (fun _ => (0:ℝ)) (r (φ (ψ k)) (ω (ψ k)) i) :=
      ae_all_iff.2 fun k => ae_not_root (mX := mX) fun i =>
        Sum.elim Complex.im (fun _ => (0:ℝ)) (r (φ (ψ k)) (ω (ψ k)) i)
    refine ⟨ψ, hψ, ?_⟩
    filter_upwards [h1', h2] with p h3 h4
    have h5 := fun k => Qcirc_lg (N (φ (ψ k))) (r (φ (ψ k)) (ω (ψ k))) (p := p) (meas_kerCyl _ _) fun i => by
      have h6 := h4 k i
      generalize r (φ (ψ k)) (ω (ψ k)) i = s at h6
      rcases s with w' | b
      · exact h6
      · simp
    refine ⟨fun k => (h5 k).1, h3.congr fun k => ?_⟩
    rw [(h5 k).2, add_sub_cancel_right]
    rfl

/-- **The converse of (1.6) for Δ > 1.**  If μ_L = N_L⁻¹ Σ_i δ_{w_i} converges weakly on the cylinder with its two ends, in
probability, to the string measure, then the fused sums (eq:finite) satisfy (3.15) in measure. -/
theorem limitAB_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {b z : ℝ} {l T : ℕ → Circ → ℝ}
    (hl : NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z l)
    (hT : LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l j x)) T)
    {I : ℕ → Circ → ℝ → ℝ} (hI : (circHeights Δ hΔ).Momentum (holes l T) I)
    {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L))
    [∀ L, IsProbabilityMeasure (P L)] {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    {c : ℕ → ℕ → ℂ → ℂ} (hcm : ∀ L l, Measurable (c L l))
    (hc : ∀ l, ∀ᵐ p : ℝ × ℝ, (∀ L, c L l (wL p) ≠ 0) ∧ Tendsto (fun L => lg (N L) (c L l (wL p))) atTop (𝓝 0))
    (hw : ∀ (f : C(OnePoint ℂ, ℝ)) (ε : ℝ), 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |∫ q, f (zeta q) ∂(rootM (N L) (cyl ∘ r L ω)) -
      ∫ q, f (zeta q) ∂(target volume (Real.arcosh Δ) (fun j x => T j x - holes l T j x) (fun x v => (Sum.inl (x, v) : Cyl)))|})
        atTop (𝓝 0)) :
    LimitAB (circHeights Δ hΔ) P I (fun x : ℝ => (x : Circ)) (volume.restrict (Ioc (0:ℝ) (2*π))) (fun L => (N L : ℝ)) fun L ω =>
      fused (fun l w => c L l w * Complex.sin ((w + 2 * l * Real.arcosh Δ * Complex.I) / 2) ^ N L) (Qcirc (r L ω))
        (Real.arcosh Δ) := by
  have h1 := AddCircle.measurePreserving_mk (2*π) 0
  rw [zero_add] at h1
  exact limitAB_circle Measure.restrict_le_self.absolutelyContinuous h1.quasiMeasurePreserving hΔ hl hT hI P hN r hcm hc hw

/-! ### (3.15) is equivalent to Theorem A(i) -/

/-- **(3.15) and (1.6) are equivalent at Δ = 1.**  Under the other hypotheses of `thmA_isotropic`, (3.15) in the form `LimitAB`
holds if and only if μ_L converges weakly on the sphere, in probability, to the string measure. -/
theorem thmA_isotropic_iff {l T : ℝ → ℝ → ℕ → ℝ → ℝ}
    (hl : ∀ z b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l z b))
    (hT : ∀ z b, LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l z b j x)) (T z b))
    {b z ν : ℝ} (hz : z ≤ 0)
    (hd : HasDerivAt (fun z => pressureTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2)))
      (fun j x => j / (π * (x ^ 2 + (j:ℝ) ^ 2))) 1 b (l z b)) (ν - 1/2) z)
    {I : ℕ → ℝ → ℝ → ℝ} (hI : lineHeights.Momentum (holes (l z b) (T z b)) I) (e : Ends)
    {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L))
    [∀ L, IsProbabilityMeasure (P L)]
    {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → OnePoint ℂ)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, r L ω (σ i) = OnePoint.map (starRingEnd ℂ) (r L ω i))
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0)) :
    LimitAB lineHeights P I id volume (fun L => ((e.r * L : ℕ) : ℝ)) (fun L ω =>
      fused (e.h id (fun _ => 1) Complex.I L) (Qline (r L ω)) 1) ↔
    ∀ (f : C(OnePoint ℂ, ℝ)) (ε : ℝ), 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |∫ p, f p ∂(rootM (e.r * L) (r L ω)) -
      ∫ p, f p ∂(target volume 1 (fun j x => T z b j x - holes (l z b) (T z b) j x)
        (fun x v => (((x:ℂ) + v * Complex.I : ℂ) : OnePoint ℂ)))|}) atTop (𝓝 0) := by
  constructor
  · intro h f ε hε
    exact (thmA_isotropic hl hT hz hd hI e P r hr hν h).2.2.2 f hε
  · intro h
    have h1 := limitAB_isotropic (hl z b) (hT z b) hI P e.tendsto_rL r (c := fun _ => e.c₀ id (fun _ => 1) Complex.I)
      (fun _ l => e.c₀_meas Complex.I differentiable_id (differentiable_const _) l)
      (fun k => edge_ae e.tendsto_rL (e.c₀_ae differentiable_id (differentiable_const _) rfl one_ne_zero ⟨1, one_ne_zero⟩) k) h
    have e1 : ∀ L, e.h id (fun _ => 1) Complex.I L =
        fun (l : ℕ) w => e.c₀ id (fun _ => 1) Complex.I l w * ((w + 2 * l * Complex.I) / 2) ^ (e.r * L) := by
      intro L
      funext l w
      rw [e.h_eq]
      congr 2
      change w/2 + l * Complex.I = _
      ring
    simp only [e1]
    exact h1

/-- **(3.15) and (1.6) are equivalent for Δ > 1.**  Under the other hypotheses of `thmA_easyAxis`, (3.15) in the form `LimitAB`
holds if and only if μ_L converges weakly on the cylinder with its two ends, in probability, to the string measure. -/
theorem thmA_easyAxis_iff {Δ : ℝ} (hΔ : 1 < Δ) {l T : ℝ → ℝ → ℕ → Circ → ℝ}
    (hl : ∀ z b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l z b))
    (hT : ∀ z b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l z b j x)) (T z b))
    {b z ν : ℝ} (hz : z ≤ 0)
    (hd : HasDerivAt (fun z => pressureTBA volume (sCirc (Real.arcosh Δ)) (fun j => aCirc (j * Real.arcosh Δ))
      (Real.sinh (Real.arcosh Δ)) b (l z b)) (ν - 1/2) z)
    {I : ℕ → Circ → ℝ → ℝ} (hI : (circHeights Δ hΔ).Momentum (holes (l z b) (T z b)) I) (e : Ends)
    {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L))
    [∀ L, IsProbabilityMeasure (P L)]
    {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cyl (r L ω (σ i)) = conjCyl (cyl (r L ω i)))
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0)) :
    LimitAB (circHeights Δ hΔ) P I (fun x : ℝ => (x : Circ)) (volume.restrict (Ioc (0:ℝ) (2*π))) (fun L => ((e.r * L : ℕ) : ℝ))
      (fun L ω => fused (e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) (Qcirc (r L ω)) (Real.arcosh Δ)) ↔
    ∀ (f : C(OnePoint ℂ, ℝ)) (ε : ℝ), 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |∫ q, f (zeta q) ∂(rootM (e.r * L) (cyl ∘ r L ω)) -
      ∫ q, f (zeta q) ∂(target volume (Real.arcosh Δ) (fun j x => T z b j x - holes (l z b) (T z b) j x)
        (fun x v => (Sum.inl (x, v) : Cyl)))|}) atTop (𝓝 0) := by
  constructor
  · intro h f ε hε
    exact (thmA_easyAxis hΔ hl hT hz hd hI e P r hr hν h).2.2.2 f hε
  · intro h
    have hc0 : Complex.cos 0 ≠ 0 := by rw [Complex.cos_zero]; exact one_ne_zero
    have hs1 : ∃ v, Complex.sin v ≠ 0 := ⟨((π/2 : ℝ) : ℂ), by rw [← Complex.ofReal_sin, Real.sin_pi_div_two]; simp⟩
    have h1 := limitAB_easyAxis hΔ (hl z b) (hT z b) hI P e.tendsto_rL r
      (c := fun _ => e.c₀ Complex.sin Complex.cos (Real.arcosh Δ * Complex.I))
      (fun _ l => e.c₀_meas _ Complex.differentiable_sin Complex.differentiable_cos l)
      (fun k => edge_ae e.tendsto_rL (e.c₀_ae Complex.differentiable_sin Complex.differentiable_cos Complex.sin_zero hc0 hs1) k) h
    have e1 : ∀ L, e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L = fun (l : ℕ) w =>
        e.c₀ Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) l w *
          Complex.sin ((w + 2 * l * Real.arcosh Δ * Complex.I) / 2) ^ (e.r * L) := by
      intro L
      funext l w
      rw [e.h_eq]
      congr 3
      ring
    simp only [e1]
    exact h1

#print axioms limitAB_isotropic
#print axioms limitAB_circle
#print axioms limitAB_easyAxis
#print axioms thmA_isotropic_iff
#print axioms thmA_easyAxis_iff

end XXZ.AnnalsGibbs.TBA.Lim
