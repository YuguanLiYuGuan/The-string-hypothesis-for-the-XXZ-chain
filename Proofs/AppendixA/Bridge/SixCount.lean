import StringsIX.FourArcs
import StringsIX.LastFactor
import AnnalsGibbs.ClaudeTBATruncN
import Bridge.SixMod

/-!
Lemma B.1 on a compact set, for example a closed component of the common contours (13b_precision.tex:252-310,
appendices/fus_roots.tex:20-74).

The premises are `Trunc.LocalO` for an ordinary row and `Trunc.LocalT` for a type of the terminal pair at the points of the
frontier, which for a component belong to the contours.  No orientation and no regularity of the boundary are used.  The number
q_l is `cntQ`, the number of the zeros of the translate Q(· + a + (2l-1)it) in the set.

Main results: `row_counts`, `last_counts`, `count_roots`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open Set Filter Metric
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Trunc Lim
open Har (PsiO PsiT EdgeReg c₀_good)
open Inv (HolExt)
open XXZ.Step70.Angles XXZ.Step70.Angles.Contour XXZ.Paper117B.LocalCount

/-- The frontier of a component of a closed set avoids the interior of the set. -/
theorem comp_off {E : Set ℂ} (hE : IsClosed E) {z w : ℂ} (hw : w ∈ frontier (connectedComponentIn E z)) : w ∉ interior E := by
  have h := frontier_comp hE z hw
  rw [hE.frontier_eq] at h
  exact h.2

/-! ### The functions on the domain -/

variable {h : ℕ → ℂ → ℂ} {Q : ℂ → ℂ} {F : ℕ → ℕ → ℂ → ℂ} {t ε η : ℝ} {V K : Set ℂ} {a : ℂ} {u v : ℕ}

/-- The regularity on the open set V that is used for the count of the zeros. -/
structure Good (h : ℕ → ℂ → ℂ) (Q : ℂ → ℂ) (F : ℕ → ℕ → ℂ → ℂ) (t : ℝ) (V : Set ℂ) : Prop where
  isOpen : IsOpen V
  base : Differentiable ℂ Q
  site : ∀ l, DifferentiableOn ℂ (h l) V ∧ ∀ w ∈ V, h l w ≠ 0
  hol : ∀ i j, i < j → DifferentiableOn ℂ (F i j) V
  eq : ∀ i j, i < j → ∀ w ∈ V, (∀ l, i ≤ l → l ≤ j → Q (w + sh t l) ≠ 0) → F i j w = fused h Q t i j w

/-- `Good` holds off the exceptional lines, from `Inv.HolExt`, for the vertex functions of the two boundary conditions. -/
theorem Good.of_holExt (e : Ends) {s c : ℂ → ℂ} {η₀ : ℂ} (hs : Differentiable ℂ s) (hc : Differentiable ℂ c) (hη : (s η₀).re = 0)
    {E : Set ℝ} (hE : IsClosed E) (hreg : ∀ w : ℂ, w.re ∉ E → EdgeReg s c η₀ w) {L : ℕ} (hQ : Differentiable ℂ Q)
    (hQ0 : {w | Q w = 0}.Countable) (hF : HolExt (e.h s c η₀ L) Q t E F) : Good (e.h s c η₀ L) Q F t {w | w.re ∉ E} := by
  have hh : ∀ l, DifferentiableOn ℂ (e.h s c η₀ L l) {w | w.re ∉ E} := fun l => by
    have h2 : Differentiable ℂ fun w : ℂ => s (w/2 + l*η₀) ^ (e.r * L) :=
      (hs.comp (by fun_prop : Differentiable ℂ fun w : ℂ => w/2 + l*η₀)).pow _
    exact ((c₀_good e hs hc hη hreg l).2.mul h2.differentiableOn).congr fun w _ => e.h_eq s c _ L l w
  exact ⟨hE.isOpen_compl.preimage Complex.continuous_re, hQ, fun l => ⟨hh l, fun w hw => h_ne e hs hc hη (hreg w hw) L l⟩,
    hF.hol, fun i j hij w hw hw' => hol_eq hE hF hQ.continuous hQ0 (fun l => (hh l).continuousOn) hij hw hw'⟩

theorem shift_analytic {f : ℂ → ℂ} (hV : IsOpen V) (hf : DifferentiableOn ℂ f V) (ha : ∀ z ∈ K, z + a ∈ V) :
    AnalyticOnNhd ℂ (fun z => f (z + a)) K := fun z hz => by
  have h1 : AnalyticAt ℂ (fun z : ℂ => z + a) z := analyticAt_id.add analyticAt_const
  exact AnalyticAt.comp (g := f) (f := fun z : ℂ => z + a) (hf.analyticAt (hV.mem_nhds (ha z hz))) h1

/-- The finite segment with the edges 0, …, R in the coordinate z = w - a. -/
def seg (G : Good h Q F t V) (hK : IsCompact K) (ha : ∀ z ∈ K, z + a ∈ V) (R : ℕ)
    (hne : ∀ z ∈ frontier K, ∀ l ≤ R+1, Q (z + a + sh t l) ≠ 0) : Contour.Segment K 0 R where
  Q l z := Q (z + a + sh t l)
  h l z := h l (z + a)
  T i j z := F i j (z + a)
  compact := hK
  vertex l _ _ z _ := by
    have h1 : AnalyticAt ℂ (fun z : ℂ => z + a + sh t l) z := (analyticAt_id.add analyticAt_const).add analyticAt_const
    exact AnalyticAt.comp (g := Q) (f := fun z : ℂ => z + a + sh t l) (G.base.analyticAt _) h1
  vertex_ne l _ hl z hz := hne z hz l hl
  site l _ _ := shift_analytic G.isOpen (G.site l).1 ha
  site_ne l _ _ z hz := (G.site l).2 _ (ha z hz)
  analytic i j _ hij _ := shift_analytic G.isOpen (G.hol i j hij) ha
  formula i j _ hij hj z hz := G.eq i j hij _ (ha z (hK.isClosed.frontier_subset hz)) fun l _ hl => hne z hz l (hl.trans hj)

/-- A segment without the fused eigenvalue of the whole extended arc. -/
def toData {R : ℕ} (D : Contour.Segment K 0 R) : Data K 0 R where
  Q := D.Q
  h := D.h
  T := D.T
  compact := D.compact
  vertex := D.vertex
  vertex_ne := D.vertex_ne
  site := D.site
  site_ne := D.site_ne
  analytic b d h1 h2 h3 _ := D.analytic b d h1 h2 h3
  formula b d h1 h2 h3 _ := D.formula b d h1 h2 h3

/-- The number of the zeros of Q(· + a + sh t l) in K, with multiplicities. -/
def cntQ (Q : ℂ → ℂ) (t : ℝ) (a : ℂ) (K : Set ℂ) (l : ℕ) : ℕ := (Rouche.count (fun z => Q (z + a + sh t l)) K).toNat

theorem div_le_of {x y : ℂ} (hy : y ≠ 0) (hxy : ‖x‖ ≤ ε * ‖y‖) : ‖x / y‖ ≤ ε := by
  rw [norm_div, div_le_iff₀ (norm_pos_iff.2 hy)]; exact hxy

/-- **Lemma B.1 for an ordinary row** on a compact set K, for example a closed component of the contours: if `Trunc.LocalO` holds
at the points of the frontier of K, then q_1 = q_u is the least of the numbers q_1, …, q_u, q_0 = q_{u+1} ≤ q_u, and with
m = q_u - q_{u+1} the zeros of F_{0,u+1} and of 1 + Ψ_U satisfy #F_{0,u+1} + m = #(1+Ψ_U), so m ≤ N_U.  The indices are shifted
by v. -/
theorem row_counts (G : Good h Q F t V) (hK : IsCompact K) (ha : ∀ z ∈ K, z + a ∈ V) (hu : 1 ≤ u) (hv : 1 ≤ v) (hε : 0 ≤ ε)
    (h1 : ε ≤ 1/2) (h2 : (((u+2*v : ℕ) : ℝ) + 1) * ε < 1) (h3 : (((u+2*v : ℕ) : ℝ) + 3) * η < 1)
    (hl : ∀ z ∈ frontier K, LocalO h Q F t u v ε η (z + a)) (hP : AnalyticOnNhd ℂ (fun z => PsiO h F u v (z + a)) K) :
    cntQ Q t a K (v+1) = cntQ Q t a K (u+v) ∧ (∀ i, v < i → i ≤ u+v → cntQ Q t a K (u+v) ≤ cntQ Q t a K i) ∧
    cntQ Q t a K v = cntQ Q t a K (u+v+1) ∧ cntQ Q t a K (u+v+1) ≤ cntQ Q t a K (u+v) ∧
    Rouche.count (fun z => F v (u+v+1) (z + a)) K + ((cntQ Q t a K (u+v) - cntQ Q t a K (u+v+1) : ℕ) : ℤ) =
      Rouche.count (fun z => 1 + PsiO h F u v (z + a)) K ∧
    ((cntQ Q t a K (u+v) - cntQ Q t a K (u+v+1) : ℕ) : ℤ) ≤ Rouche.count (fun z => 1 + PsiO h F u v (z + a)) K := by
  have hne : ∀ z ∈ frontier K, ∀ l ≤ u+2*v+1, Q (z + a + sh t l) ≠ 0 := fun z hz => (hl z hz).1.1
  let D := toData (seg G hK ha (u+2*v) hne)
  have hY : ∀ z ∈ frontier K, ∀ l ≤ u+2*v, term h Q t l (z + a) ≠ 0 := fun z hz l hl' =>
    div_ne_zero ((G.site l).2 _ (ha z (hK.isClosed.frontier_subset hz)))
      (mul_ne_zero (hne z hz l (by omega)) (hne z hz (l+1) (by omega)))
  have hb : ∀ q ∈ fourArcs u v, q.2 ≤ u+2*v → q.1 ≤ u+2*v →
      XXZ.StringsIX.FourArcs.Both D q.1 q.2 ε := fun q hq k1 k2 k h4 h5 z hz =>
    ⟨div_le_of (hY z hz _ k2) (((hl z hz).1.2 q hq k h4 h5).1), div_le_of (hY z hz _ k1) (((hl z hz).1.2 q hq k h4 h5).2)⟩
  have h4 : XXZ.StringsIX.FourArcs.Four D v (u+v) ε := by
    refine ⟨hb (v, u+v) ?_ ?_ ?_, hb (0, v) ?_ ?_ ?_, hb (u+v, u+2*v) ?_ ?_ ?_, hb (0, u+2*v) ?_ ?_ ?_⟩ <;>
      first | (simp [fourArcs]; done) | (simp only; omega)
  have k0 : (0:ℕ) < v := by omega
  have k1 : v < u+v := by omega
  have k2 : u+v < u+2*v := by omega
  obtain ⟨c1, c2, c3, c4, _⟩ := XXZ.StringsIX.FourArcs.counts k0 k1 k2 h4 hε h2
  have c5 := Data.zeros D (XXZ.StringsIX.FourArcs.arcs k0 k1 k2) (XXZ.StringsIX.FourArcs.four_dominates k0 k1 k2 h4) hε h2 h1 hP
    (fun z hz => (hl z hz).2.psi) (fun z hz => by
      have e1 := (hl z hz).2.sep
      have e2 : 0 < ‖1 + PsiO h F u v (z + a)‖ := norm_pos_iff.2 (hl z hz).2.one
      calc ((((u+2*v : ℕ) : ℝ) + 1) * ε + 2 * ε) * max 1 ‖PsiO h F u v (z + a)‖ =
            (((u+2*v : ℕ) : ℝ) + 3) * (ε * max 1 ‖PsiO h F u v (z + a)‖) := by ring
        _ ≤ (((u+2*v : ℕ) : ℝ) + 3) * (η * ‖1 + PsiO h F u v (z + a)‖) := mul_le_mul_of_nonneg_left e1 (by positivity)
        _ = (((u+2*v : ℕ) : ℝ) + 3) * η * ‖1 + PsiO h F u v (z + a)‖ := by ring
        _ < 1 * ‖1 + PsiO h F u v (z + a)‖ := mul_lt_mul_of_pos_right h3 e2
        _ = _ := one_mul _)
  exact ⟨c1, c2, c3, c4, c5.1, c5.2⟩

/-- The heights of the edges for the two complementary arcs [0,u] and [u,s]. -/
def lastH (u s i : ℕ) : ℝ := if i = 0 ∨ i = u ∨ i = s then 1 else 0

theorem lastH_one {s i : ℕ} (h : i = 0 ∨ i = u ∨ i = s) : lastH u s i = 1 := ite_eq_left h
theorem lastH_zero {s i : ℕ} (h : ¬ (i = 0 ∨ i = u ∨ i = s)) : lastH u s i = 0 := ite_eq_right h

/-- **The count for a type of the terminal pair** (13b_precision.tex:282-292) on a compact set K: if `Trunc.LocalT` holds at the
points of the frontier and Q_0 has at most as many zeros in K as F_{0,s}, (6.3), then q_1 = q_u, q_{u+1} = q_s = q_0,
these are the least numbers in the two groups, and q_u ≤ N_U. -/
theorem last_counts (G : Good h Q F t V) (hK : IsCompact K) (ha : ∀ z ∈ K, z + a ∈ V) (hu : 1 ≤ u) (hv : 1 ≤ v) (hε : 0 ≤ ε)
    (h2 : (((u+v : ℕ) : ℝ) + 1) * ε < 1) {ς : ℂ} (hς : ς ≠ 0)
    (hQ : ∀ w, Q (w + (2 * (u+v : ℕ) * t : ℝ) * Complex.I) = ς * Q w)
    (hl : ∀ z ∈ frontier K, LocalT h Q F t ς u v ε η (z + a)) (hP : AnalyticOnNhd ℂ (fun z => PsiT ς F u v (z + a)) K)
    (hP0 : ∀ z ∈ frontier K, PsiT ς F u v (z + a) ≠ 0)
    (hdiv : Rouche.count (fun z => Q (z + a + sh t 0)) K ≤ Rouche.count (fun z => F 0 (u+v) (z + a)) K) :
    cntQ Q t a K 1 = cntQ Q t a K u ∧ cntQ Q t a K (u+1) = cntQ Q t a K (u+v) ∧ cntQ Q t a K (u+v) = cntQ Q t a K 0 ∧
    (∀ i, 0 < i → i ≤ u → cntQ Q t a K u ≤ cntQ Q t a K i) ∧
    (∀ i, u < i → i ≤ u+v → cntQ Q t a K (u+v) ≤ cntQ Q t a K i) ∧
    (cntQ Q t a K u : ℤ) ≤ Rouche.count (fun z => 1 + PsiT ς F u v (z + a)) K := by
  have hper : ∀ (w : ℂ) (l : ℕ), Q (w + sh t (l + (u+v))) = ς * Q (w + sh t l) := fun w l => by
    rw [← hQ]; congr 1; unfold sh; push_cast; ring
  have hne : ∀ z ∈ frontier K, ∀ l ≤ u+v+1, Q (z + a + sh t l) ≠ 0 := fun z hz l hl' => by
    rcases Nat.lt_or_ge (u+v) l with h4 | h4
    · obtain rfl : l = 1 + (u+v) := by omega
      rw [hper]; exact mul_ne_zero hς ((hl z hz).1.1 1 (by omega))
    · exact (hl z hz).1.1 l h4
  let D := seg G hK ha (u+v) hne
  have hY : ∀ z ∈ frontier K, ∀ l ≤ u+v, term h Q t l (z + a) ≠ 0 := fun z hz l hl' =>
    div_ne_zero ((G.site l).2 _ (ha z (hK.isClosed.frontier_subset hz)))
      (mul_ne_zero (hne z hz l (by omega)) (hne z hz (l+1) (by omega)))
  have L1 : Endpoints (lastH u (u+v)) 0 u := ⟨hu, fun i h4 h5 => by
    rw [lastH_zero (by omega), lastH_one (by omega), lastH_one (by omega)]; norm_num⟩
  have L2 : Endpoints (lastH u (u+v)) u (u+v) := ⟨by omega, fun i h4 h5 => by
    rw [lastH_zero (by omega), lastH_one (by omega), lastH_one (by omega)]; norm_num⟩
  have hdom : D.Dominates (lastH u (u+v)) ε := by
    intro i j _ hi _ hj hij z hz
    have h5 : lastH u (u+v) i < lastH u (u+v) j := hij.2 i left_mem_uIcc hij.1
    have h6 : j = 0 ∨ j = u ∨ j = u+v := by
      by_contra h7
      rw [lastH_zero h7] at h5
      unfold lastH at h5; split_ifs at h5 <;> norm_num at h5
    have h7 : ∀ k ∈ uIcc i j, k ≠ j → ¬ (k = 0 ∨ k = u ∨ k = u+v) := fun k hk hkj h8 => by
      have := hij.2 k hk hkj
      rw [lastH_one h8, lastH_one h6] at this; exact lt_irrefl _ this
    have h8 := h7 i left_mem_uIcc hij.1
    have h9 : ¬ (i < u ∧ u < j) := fun h9 => h7 u (mem_uIcc.2 (.inl ⟨h9.1.le, h9.2.le⟩)) h9.2.ne (by omega)
    have h10 : ¬ (j < u ∧ u < i) := fun h9 => h7 u (mem_uIcc.2 (.inr ⟨h9.1.le, h9.2.le⟩)) h9.1.ne' (by omega)
    refine div_le_of (hY z hz _ hj) ?_
    rcases Nat.lt_or_ge i u with h11 | h11
    · have h12 := (hl z hz).1.2 (0, u) (by simp [twoArcs]) i (by simp only; omega) h11
      rcases (show j = 0 ∨ j = u by omega) with rfl | rfl
      · exact h12.1
      · exact h12.2
    · have h12 := (hl z hz).1.2 (u, u+v) (by simp [twoArcs]) i (by simp only; omega) (by simp only; omega)
      rcases (show j = u ∨ j = u+v by omega) with h13 | h13
      · rw [h13]; exact h12.1
      · rw [h13]; exact h12.2
  have hp : ∀ z ∈ frontier K, D.Q (u+v) z = ς * D.Q 0 z := fun z _ => by
    have := hper (z + a) 0
    rwa [zero_add] at this
  obtain ⟨c1, c2, c3, c4, c5⟩ := XXZ.StringsIX.LastPair.terminal D L1 L2 hdom hε h2 hP hp (fun z hz => by
      have h4 : F u (u+v) (z + a) ≠ 0 := fun h4 => hP0 z hz (by unfold PsiT; rw [h4, div_zero])
      change PsiT ς F u v (z + a) * F u (u+v) (z + a) = ς * F 0 u (z + a)
      exact div_mul_cancel₀ _ h4) (fun z hz => (hl z hz).2.one) hdiv
  refine ⟨c1, c2, ?_, c3, c4, c5⟩
  have h4 : (fun z => Q (z + a + sh t (u+v))) = (fun _ => ς) * fun z => Q (z + a + sh t 0) := by
    funext z
    have := hper (z + a) 0
    rwa [zero_add] at this
  unfold cntQ
  have h5 : AnalyticOnNhd ℂ (fun z => Q (z + a + sh t 0)) K := D.vertex 0 le_rfl (by omega)
  have h6 : AnalyticOnNhd ℂ (fun _ : ℂ => ς) K := analyticOnNhd_const
  rw [h4, Rouche.count_mul hK h6 h5 (fun _ _ => hς) fun z hz => hne z hz 0 (by omega),
    Rouche.count_zero h6 fun _ _ => hς, zero_add]

/-! ### The number of the roots -/

/-- The number of the zeros of a finite product is the sum of the numbers of the zeros of its factors. -/
theorem count_prod {ι : Type*} (hK : IsCompact K) {f : ι → ℂ → ℂ} (T : Finset ι) (hf : ∀ i ∈ T, AnalyticOnNhd ℂ (f i) K)
    (h0 : ∀ i ∈ T, ∀ z ∈ frontier K, f i z ≠ 0) :
    Rouche.count (fun z => ∏ i ∈ T, f i z) K = ∑ i ∈ T, Rouche.count (f i) K := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using Rouche.count_zero (K := K) (f := fun _ => (1:ℂ)) analyticOnNhd_const fun _ _ => one_ne_zero
  | insert i T hi ih =>
    rw [Finset.sum_insert hi, ← ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)) fun j hj =>
        h0 j (Finset.mem_insert_of_mem hj),
      ← Rouche.count_mul hK (hf i (Finset.mem_insert_self _ _)) (fun z hz => by
        exact Finset.analyticAt_fun_prod T fun j hj => hf j (Finset.mem_insert_of_mem hj) z hz)
      (h0 i (Finset.mem_insert_self _ _))
        fun z hz => Finset.prod_ne_zero_iff.2 fun j hj => h0 j (Finset.mem_insert_of_mem hj) z hz]
    congr 1; funext z; simp [Finset.prod_insert hi]

open Classical in
/-- An entire function with simple zeros and at most one zero in K. -/
theorem count_one {f : ℂ → ℂ} (h1 : Differentiable ℂ f) (h2 : ∀ u, f u = 0 → deriv f u ≠ 0)
    (h3 : ∀ u ∈ K, ∀ u' ∈ K, f u = 0 → f u' = 0 → u = u') : Rouche.count f K = if ∃ u ∈ K, f u = 0 then 1 else 0 := by
  have hf : AnalyticOnNhd ℂ f K := fun z _ => h1.analyticAt z
  split_ifs with h
  · obtain ⟨u, hu, h0⟩ := h
    unfold Rouche.count
    rw [finsum_eq_single _ u fun z hz => ?_]
    · rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hf hu, order_simple h1 h2 u, ite_eq_left h0]; rfl
    · by_cases hzK : z ∈ K
      · exact Rouche.divisor_zero hf fun h4 => hz (h3 z hzK u hu h4 h0)
      · exact Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hzK
  · exact Rouche.count_zero hf fun z hz h4 => h ⟨z, hz, h4⟩

/-- **The number of the zeros of a Baxter polynomial in K is the number of the roots with a representative in K.**  Here
f_i are the factors, entire functions with simple zeros and at most one zero in K. -/
theorem count_roots {n : ℕ} (hK : IsCompact K) {f : Fin n → ℂ → ℂ} (h1 : ∀ i, Differentiable ℂ (f i))
    (h2 : ∀ i u, f i u = 0 → deriv (f i) u ≠ 0) (h3 : ∀ i, ∀ u ∈ K, ∀ u' ∈ K, f i u = 0 → f i u' = 0 → u = u')
    (h4 : ∀ z ∈ frontier K, ∏ i, f i z ≠ 0) :
    Rouche.count (fun z => ∏ i, f i z) K = ({i | ∃ u ∈ K, f i u = 0}.ncard : ℤ) := by
  classical
  rw [count_prod hK Finset.univ (fun i _ z _ => (h1 i).analyticAt z) fun i _ z hz h0 =>
      h4 z hz (Finset.prod_eq_zero (Finset.mem_univ i) h0),
    Finset.sum_congr rfl fun i _ => count_one (h1 i) (h2 i) (h3 i), Finset.sum_boole, Set.ncard_eq_toFinset_card']
  congr 2; ext i; simp

#print axioms Good.of_holExt
#print axioms row_counts
#print axioms last_counts
#print axioms count_roots

end XXZ.AnnalsGibbs.TBA.Bridge.Six
