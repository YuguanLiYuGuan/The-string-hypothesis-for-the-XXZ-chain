import AnnalsGibbs.ClaudeTBARes2
import AnnalsGibbs.ClaudeTBARes3
import AnnalsGibbs.ClaudeTBASplitB2
import AnnalsGibbs.ClaudeTBASplitC
import AnnalsGibbs.ClaudeTBAThmR

/-!
# The limit (5.23) off resonance

Let α = p/s in lowest terms, η₀ = iπα.  For one eigenvector of the chain, Q is its Baxter polynomial, A = F_{0s}, B = F_{1,s+1},
C = F_{1s}, D = F_{0,s+1} are the fused eigenvalues, m is the multiplier (2.4), and M_1' = [κ]M_κ is the first derivative in the
anisotropy (5.14).  The inputs about the finite chains are

* Proposition 3.2 at the last level, C/h_0 → 0 in probability, uniformly on compact subsets of |y| < π/s, x ≠ 0,
* (3.14) at D = s, A'/(rLA) → U in the same sense,
* (5.18), M_1'/(rL) → mμ_0 + μ_s in the mean,

for the chain in question and, for (5.20), for the chain with free ends.  From them the module proves

* the limits of all terms of (5.15) (11_resonance.tex:172-183),
* the identity (5.16) for the eigenvalues at almost every w,
* (5.20), μ_0 + μ_s = j - U,
* (5.21) and (5.23) along the lengths of one parity whenever the multiplier of that parity is not identically one.

The last section passes from convergence along the two parity classes to the form of (5.23) used in Theorem A(i) and in (1.6).
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Res
open Seg Lim Inv Har

/-! ### The points -/

/-- w = x + i(π+y). -/
def wp (p : ℝ × ℝ) : ℂ := wL (p.1, π + p.2)

/-- The points (x,y) with |y| < π/s and x ≠ 0. -/
def Dom (s : ℕ) : Set (ℝ × ℝ) := {p | |p.2| < π / s ∧ p.1 ≠ 0}

/-- The points w = x + i(π+y) with |y| < π/s and x ≠ 0. -/
def Str (s : ℕ) : Set ℂ := {w | |w.im - π| < π / s ∧ w.re ≠ 0}

theorem wp_re (p : ℝ × ℝ) : (wp p).re = p.1 := wL_re _
theorem wp_im (p : ℝ × ℝ) : (wp p).im = π + p.2 := by simp [wp, wL]
theorem wp_cont : Continuous wp := by unfold wp wL; fun_prop
theorem wp_inj : Function.Injective wp := fun p p' h => by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  rw [wp_re, wp_re] at h1
  rw [wp_im, wp_im] at h2
  exact Prod.ext h1 (by linarith)

theorem wp_mem {s : ℕ} {p : ℝ × ℝ} : wp p ∈ Str s ↔ p ∈ Dom s := by
  change |(wp p).im - π| < π / s ∧ (wp p).re ≠ 0 ↔ |p.2| < π / s ∧ p.1 ≠ 0
  rw [wp_re, wp_im, add_sub_cancel_left]

theorem wp_maps (s : ℕ) : MapsTo wp (Dom s) (Str s) := fun _ hp => wp_mem.2 hp

theorem exists_wp (w : ℂ) : ∃ p, wp p = w :=
  ⟨(w.re, w.im - π), Complex.ext (by rw [wp_re]) (by rw [wp_im]; ring)⟩

theorem Str_open (s : ℕ) : IsOpen (Str s) :=
  (isOpen_lt (by fun_prop : Continuous fun w : ℂ => |w.im - π|) continuous_const).inter (isOpen_ne.preimage Complex.continuous_re)

theorem Dom_open (s : ℕ) : IsOpen (Dom s) := by
  have : Dom s = wp ⁻¹' Str s := by ext p; exact wp_mem.symm
  rw [this]; exact (Str_open s).preimage wp_cont

theorem ae_wp {Z : Set ℂ} (hZ : Z.Countable) : ∀ᵐ p : ℝ × ℝ, wp p ∉ Z :=
  (hZ.preimage wp_inj).ae_notMem volume

/-- A function that is continuous at almost every point of D is measurable on D. -/
theorem aemeas_of_cont {g : ℝ × ℝ → ℂ} {D : Set (ℝ × ℝ)} (h : ∀ᵐ p : ℝ × ℝ, p ∈ D → ContinuousAt g p) :
    AEMeasurable g (volume.restrict D) := by
  have hS : MeasurableSet {p | ContinuousAt g p} := (IsGδ.setOfPred_continuousAt g).measurableSet
  have h1 : AEMeasurable g (volume.restrict {p | ContinuousAt g p}) :=
    ContinuousOn.aemeasurable (fun p hp => ContinuousAt.continuousWithinAt hp) hS
  have h2 : volume.restrict (D ∩ {p | ContinuousAt g p}) = volume.restrict D := by
    refine Measure.restrict_congr_set ?_
    filter_upwards [h] with p hp
    exact ⟨fun h3 => h3.1, fun h3 => ⟨h3, hp h3⟩⟩
  rw [← h2]
  exact h1.mono_measure (Measure.restrict_mono inter_subset_right le_rfl)

/-! ### One eigenvector -/

/-- The branch of a Baxter polynomial Q in the anisotropy η(κ) = η₀ + κ/(2s) (11_resonance.tex:17-20): q_κ(w) = Q_κ(w-η(κ))
is holomorphic in (κ,w) near κ = 0, it starts at q_0(w) = Q(w-η₀), and Q_κ(w+2πip) = ω_* Q_κ(w) with ω_*² = 1. -/
structure Line (s : ℕ) (η₀ : ℂ) (Q : ℂ → ℂ) (ω : ℂ) (q : ℂ → ℂ → ℂ) : Prop where
  sq : ω * ω = 1
  per : ∀ᶠ κ in 𝓝 (0:ℂ), ∀ v, q κ (v + 2*s*η₀) = ω * q κ v
  hol : ∀ v, AnalyticAt ℂ (fun x : ℂ × ℂ => q x.1 x.2) (0, v)
  zero : ∀ v, q 0 v = Q (v - η₀)

/-- M_1' = [κ]M_κ of (5.14) for the eigenvalues of C = F_{1s} and D = F_{0,s+1}, which are the sums (2.8) at the anisotropy
η(κ). -/
def M1 (e : Ends) (s : ℕ) (η₀ : ℂ) (L : ℕ) (ω : ℂ) (q : ℂ → ℂ → ℂ) (w : ℂ) : ℂ :=
  deriv (MK ω (hK e s η₀ L 0) (FK s η₀ q (hK e s η₀ L) 1 s) (FK s η₀ q (hK e s η₀ L) 0 (s+1)) w) 0

section One
variable {s : ℕ} {η₀ ω w : ℂ} {Q : ℂ → ℂ} {q : ℂ → ℂ → ℂ} {e : Ends} {L : ℕ}

theorem Line.ω_ne (l : Line s η₀ Q ω q) : ω ≠ 0 := left_ne_zero_of_mul_eq_one l.sq

theorem Line.ω_norm (l : Line s η₀ Q ω q) : ‖ω‖ = 1 := by
  have h := congrArg norm l.sq
  rw [norm_mul, norm_one] at h
  nlinarith [norm_nonneg ω]

/-- No factor q_l vanishes at w. -/
def NV (s : ℕ) (η₀ : ℂ) (q : ℂ → ℂ → ℂ) (w : ℂ) : Prop := ∀ l ≤ s+1, q 0 (w + 2*l*η₀) ≠ 0

theorem Line.ne_all (hs : 1 ≤ s) (hl : Line s η₀ Q ω q) (h : NV s η₀ q w) (l : ℕ) : q 0 (w + 2*l*η₀) ≠ 0 := by
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    rcases le_or_gt l (s+1) with h1 | h1
    · exact h l h1
    · obtain ⟨k, rfl⟩ : ∃ k, l = k + s := ⟨l - s, by omega⟩
      have h2 := hl.per.self_of_nhds (w + 2*k*η₀)
      rw [show w + 2*((k+s : ℕ):ℂ)*η₀ = w + 2*k*η₀ + 2*s*η₀ by push_cast; ring, h2]
      exact mul_ne_zero hl.ω_ne (ih k (by omega))

/-- The factors q_l vanish only at countably many points. -/
theorem NV_countable (hl : Line s η₀ Q ω q) (hz : {v | Q v = 0}.Countable) : {w | ¬ NV s η₀ q w}.Countable := by
  have h1 : {w | ¬ NV s η₀ q w} ⊆ ⋃ l : ℕ, (fun w : ℂ => w + (2*l*η₀ - η₀)) ⁻¹' {v | Q v = 0} := fun w hw => by
    unfold NV at hw
    simp only [mem_ofPred_eq, not_forall, not_not] at hw
    obtain ⟨l, -, h2⟩ := hw
    refine mem_iUnion.2 ⟨l, ?_⟩
    change Q (w + (2*l*η₀ - η₀)) = 0
    rw [hl.zero] at h2
    rw [← h2]; congr 1; ring
  exact (countable_iUnion fun l => hz.preimage (add_left_injective _)).mono h1

theorem Line.branch (l : Line s η₀ Q ω q) (hs : 1 ≤ s) {p : ℤ} (hp : (s:ℂ) * η₀ = p * (π * Complex.I)) (h : Reg η₀ w)
    (h0 : NV s η₀ q w) : Branch s η₀ ω (mult e s p η₀ L w) q (hK e s η₀ L) w where
  one_le := hs
  sq := l.sq
  per := l.per
  holq := l.hol
  holh j _ := hK_an e h L j
  q_ne := by simpa using h0 0 (by omega)
  h_ne := hK_ne e h L 0
  h_s := hK_mult e hs hp h L

/-- The sums at κ = 0 are those of `fused`. -/
theorem Line.FK_zero (l : Line s η₀ Q ω q) {t : ℝ} (ht : η₀ = t * Complex.I) (i j : ℕ) (v : ℂ) :
    FK s η₀ q (hK e s η₀ L) i j 0 v = fused (e.h Complex.sinh Complex.cosh η₀ L) Q t i j v := by
  have h1 : ∀ k : ℕ, q 0 (v + 2*k*η₀) = Q (v + ((2*(k:ℝ) - 1) * t : ℝ) * Complex.I) := fun k => by
    rw [l.zero]; congr 1; rw [ht]; push_cast; ring
  unfold FK fused hK
  simp only [etaK_zero, h1]

/-- Near a point where no factor vanishes the holomorphic functions F_ij are the sums. -/
theorem Line.F_eq (l : Line s η₀ Q ω q) (hs : 1 ≤ s) {t : ℝ} (ht : η₀ = t * Complex.I) {F : ℕ → ℕ → ℂ → ℂ}
    (hF : HolExt (e.h Complex.sinh Complex.cosh η₀ L) Q t {0} F) (hw : w.re ≠ 0) (h0 : NV s η₀ q w) {i j : ℕ} (hij : i < j) :
    ∀ᶠ v in 𝓝 w, F i j v = FK s η₀ q (hK e s η₀ L) i j 0 v := by
  have c1 : ∀ v, ContinuousAt (q 0) v := fun v =>
    ContinuousAt.comp (g := fun x : ℂ × ℂ => q x.1 x.2) (f := fun u : ℂ => ((0:ℂ), u)) (l.hol v).continuousAt
      (by fun_prop : Continuous fun u : ℂ => ((0:ℂ), u)).continuousAt
  have c2 : ∀ k ∈ Finset.range (s+2), ∀ᶠ v in 𝓝 w, q 0 (v + 2*k*η₀) ≠ 0 := fun k hk =>
    (ContinuousAt.comp (f := fun v : ℂ => v + 2*k*η₀) (c1 _)
      (by fun_prop : Continuous fun v : ℂ => v + 2*k*η₀).continuousAt).eventually_ne
      (h0 k (by have := Finset.mem_range.1 hk; omega))
  filter_upwards [(Finset.eventually_all _).2 c2, (isOpen_ne.preimage Complex.continuous_re).mem_nhds hw] with v h1 h2
  rw [l.FK_zero ht]
  refine hF.eq i j hij v (by simpa using h2) fun k => ?_
  have h3 := l.ne_all hs (fun k hk => h1 k (Finset.mem_range.2 (by omega))) k
  rw [l.zero] at h3
  convert h3 using 2
  rw [ht]; push_cast; ring

/-- [κ]R(κ,v) is continuous in v for a holomorphic function R. -/
theorem deriv_cont {R : ℂ × ℂ → ℂ} (h1 : AnalyticAt ℂ R (0, w)) : ContinuousAt (fun v => deriv (fun κ => R (κ, v)) 0) w := by
  have h2 : ∀ᶠ v in 𝓝 w, deriv (fun κ => R (κ, v)) 0 = fderiv ℂ R (0, v) (1, 0) := by
    have t : Tendsto (fun v : ℂ => ((0:ℂ), v)) (𝓝 w) (𝓝 (0, w)) := (by fun_prop : Continuous fun v : ℂ => ((0:ℂ), v)).tendsto w
    filter_upwards [t.eventually h1.eventually_analyticAt] with v hv
    exact (HasFDerivAt.comp_hasDerivAt_of_eq (f := fun κ : ℂ => (κ, v)) (0:ℂ) hv.differentiableAt.hasFDerivAt
      ((hasDerivAt_id (0:ℂ)).prodMk (hasDerivAt_const (0:ℂ) v)) rfl).deriv
  refine ContinuousAt.congr ?_ (h2.mono fun v hv => hv.symm)
  have c1 : ContinuousAt (fun v : ℂ => fderiv ℂ R (0, v)) w :=
    ContinuousAt.comp (g := fderiv ℂ R) (f := fun v : ℂ => ((0:ℂ), v)) h1.fderiv.continuousAt
      (by fun_prop : Continuous fun v : ℂ => ((0:ℂ), v)).continuousAt
  exact c1.clm_apply continuousAt_const

/-- M_κ(v) is holomorphic in (κ,v) near (0,w). -/
theorem MK_an {h₀ : ℂ → ℂ → ℂ} {C D : ℂ → ℂ → ℂ} (hω0 : ω ≠ 0) (ah : AnalyticAt ℂ (fun x : ℂ × ℂ => h₀ x.1 x.2) (0, w))
    (h0 : h₀ 0 w ≠ 0) (aC : AnalyticAt ℂ (fun x : ℂ × ℂ => C x.1 x.2) (0, w))
    (aD : AnalyticAt ℂ (fun x : ℂ × ℂ => D x.1 x.2) (0, w)) : AnalyticAt ℂ (fun x : ℂ × ℂ => MK ω h₀ C D x.2 x.1) (0, w) := by
  have a1 : AnalyticAt ℂ (fun x : ℂ × ℂ => x.1) (0, w) := analyticAt_fst
  have a2 : AnalyticAt ℂ (fun x : ℂ × ℂ => x.2) (0, w) := analyticAt_snd
  have sh : ∀ {G : ℂ → ℂ → ℂ}, AnalyticAt ℂ (fun x : ℂ × ℂ => G x.1 x.2) (0, w) →
      AnalyticAt ℂ (fun x : ℂ × ℂ => G x.1 (x.2 - x.1)) (0, w) := fun {G} hG =>
    AnalyticAt.comp₂ (h := fun x : ℂ × ℂ => G x.1 x.2) (f := fun x : ℂ × ℂ => x.1) (g := fun x : ℂ × ℂ => x.2 - x.1)
      (by simpa using hG) a1 (a2.sub a1)
  have z0 : AnalyticAt ℂ (fun x : ℂ × ℂ => h₀ 0 x.2) (0, w) :=
    AnalyticAt.comp₂ (h := fun x : ℂ × ℂ => h₀ x.1 x.2) (f := fun _ : ℂ × ℂ => (0:ℂ)) (g := fun x : ℂ × ℂ => x.2) ah
      analyticAt_const a2
  have r1 : AnalyticAt ℂ (fun x : ℂ × ℂ => rootH h₀ x.2 x.1) (0, w) := by
    unfold rootH
    refine z0.fun_mul (((ah.fun_mul (sh ah)).fun_div (z0.fun_pow 2) (pow_ne_zero 2 h0)).cpow analyticAt_const ?_)
    simp only [sub_zero]
    rw [← sq, div_self (pow_ne_zero 2 h0)]; exact Complex.one_mem_slitPlane
  unfold MK
  simp only [smul_eq_mul]
  refine ((analyticAt_const.fun_mul r1).fun_inv ?_).fun_mul ((sh aD).fun_sub (sh aC))
  rw [rootH_zero h0]; exact mul_ne_zero hω0 h0

/-- M_1' is continuous in w wherever no factor vanishes. -/
theorem Line.M1_cont (l : Line s η₀ Q ω q) (hs : 1 ≤ s) {p : ℤ} (hp : (s:ℂ) * η₀ = p * (π * Complex.I)) (h : Reg η₀ w)
    (h0 : NV s η₀ q w) : ContinuousAt (M1 e s η₀ L ω q) w := by
  have b := l.branch (e := e) (L := L) hs hp h h0
  have a := fun i j (hj : j ≤ s+1) => (isF_FK (i := i) b hj fun k hk => h0 k ((Finset.mem_Icc.1 hk).2.trans hj)).1
  exact deriv_cont
    (R := fun x : ℂ × ℂ => MK ω (hK e s η₀ L 0) (FK s η₀ q (hK e s η₀ L) 1 s) (FK s η₀ q (hK e s η₀ L) 0 (s+1)) x.2 x.1)
    (MK_an l.ω_ne (hK_an e h L 0) (hK_ne e h L 0) (a 1 s (by omega)) (a 0 (s+1) le_rfl))

end One

/-! ### The inputs about the chains -/

/-- η₀ = iπα. -/
abbrev eta0 (α : ℝ) : ℂ := ((π*α : ℝ) : ℂ) * Complex.I

section Chains
variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)]

/-- The inputs about the finite chains with the ends e at α = p/s.  The sample a runs over the common eigenvectors of one sector
of the chain of length L, P_L is the normalized sector state, and r_L(a) are the roots.

`line`, `hol`: for each eigenvector the branch of its Baxter polynomial in the anisotropy, and the holomorphic functions F_ij
given by the sums (2.8).
`small`: Proposition 3.2 at the last level D = s, C_*/h_0 → 0 in probability, uniformly on compact subsets of |y| < π/s, x ≠ 0;
C_* = F_{1s}.
`split`: (3.14) at D = s, A'/(rLA) → U in the same sense; A = F_{0s}.
`first`: (5.18), E_L|M_1'/(rL) - (mμ_0+μ_s)| → 0 at almost every w along the filter 𝔉 of lengths; m is the multiplier (2.4) of
the length L. -/
structure Inputs (𝔉 : Filter ℕ) (s : ℕ) (p : ℤ) (α : ℝ) (e : Ends) (P : ∀ L, Measure (Ω L)) {n : ∀ L, Ω L → ℕ}
    (r : ∀ L a, Fin (n L a) → ℂ ⊕ Bool) (ω : ∀ L, Ω L → ℂ) (q : ∀ L, Ω L → ℂ → ℂ → ℂ) (F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ)
    (U μ₀ μ₁ : ℂ → ℂ) : Prop where
  line : ∀ L a, Line s (eta0 α) (Qplane (r L a)) (ω L a) (q L a)
  hol : ∀ L a, HolExt (e.h Complex.sinh Complex.cosh (eta0 α) L) (Qplane (r L a)) (π*α) {0} (F L a)
  small : ProbZero P (Str s) fun L a w => F L a 1 s w / e.h Complex.sinh Complex.cosh (eta0 α) L 0 w
  split : ProbZero P (Str s) fun L a w => logDeriv (F L a 0 s) w / ((e.r*L : ℕ) : ℂ) - U w
  first : ∀ᵐ x : ℝ × ℝ, x ∈ Dom s → Tendsto (fun L => ∫⁻ a, ‖M1 e s (eta0 α) L (ω L a) (q L a) (wp x) / ((e.r*L : ℕ) : ℂ) -
    (mult e s p (eta0 α) L (wp x) * μ₀ (wp x) + μ₁ (wp x))‖ₑ ∂P L) 𝔉 (𝓝 0)

variable {𝔉 : Filter ℕ} {s : ℕ} {p : ℤ} {α : ℝ} {e : Ends} {P : ∀ L, Measure (Ω L)} {n : ∀ L, Ω L → ℕ}
  {r : ∀ L a, Fin (n L a) → ℂ ⊕ Bool} {ω : ∀ L, Ω L → ℂ} {q : ∀ L, Ω L → ℂ → ℂ → ℂ} {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ}
  {U μ₀ μ₁ : ℂ → ℂ}

theorem eta0_per (hα : (s:ℝ) * α = p) : (s:ℂ) * eta0 α = p * (π * Complex.I) := by
  have h : ((s:ℝ):ℂ) * (α:ℂ) = ((p:ℝ):ℂ) := by rw [← Complex.ofReal_mul, hα]
  unfold eta0
  push_cast at h ⊢
  linear_combination (π * Complex.I) * h

theorem hK_zero (e : Ends) (s : ℕ) (η₀ : ℂ) (L l : ℕ) : hK e s η₀ L l 0 = e.h Complex.sinh Complex.cosh η₀ L l := by
  funext v; unfold hK; rw [etaK_zero]

theorem hK_diff {η₀ w : ℂ} (e : Ends) (s : ℕ) (h : Reg η₀ w) (L l : ℕ) :
    DifferentiableAt ℂ (e.h Complex.sinh Complex.cosh η₀ L l) w := by
  rw [← hK_zero e s]
  exact DifferentiableAt.comp (g := fun x : ℂ × ℂ => hK e s η₀ L l x.1 x.2) (f := fun v : ℂ => ((0:ℂ), v)) w
    (hK_an e h L l).differentiableAt (by fun_prop)

/-- p_s for the sums at κ = 0. -/
def psE (e : Ends) (s : ℕ) (η₀ : ℂ) (L : ℕ) (q : ℂ → ℂ → ℂ) (w : ℂ) : ℂ :=
  pS s (hK e s η₀ L) (FK s η₀ q (hK e s η₀ L) 0 s) (FK s η₀ q (hK e s η₀ L) 1 (s+1)) w

/-- B_* ∂_wA/(h h_s) for the sums at κ = 0. -/
def usE (e : Ends) (s : ℕ) (η₀ : ℂ) (L : ℕ) (q : ℂ → ℂ → ℂ) (w : ℂ) : ℂ :=
  uS s (hK e s η₀ L) (FK s η₀ q (hK e s η₀ L) 0 s) (FK s η₀ q (hK e s η₀ L) 1 (s+1)) w

theorem Van.of_ne [∀ L, DiscreteMeasurableSpace (Ω L)] {D : Set (ℝ × ℝ)} {u g g' : ∀ L, Ω L → ℝ × ℝ → ℂ}
    (hu : Van 𝔉 D P fun L a x => u L a x - 1) (hg : Van 𝔉 D P g')
    (h : ∀ᶠ L in 𝔉, ∀ a, ∀ᵐ x : ℝ × ℝ, x ∈ D → u L a x ≠ 0 → g L a x = g' L a x) : Van 𝔉 D P g :=
  hu.of_two hg fun K _ hKD ε hε => ⟨min 1 ε, lt_min one_pos hε, h.mono fun L hL a => (hL a).mono fun x hx h1 h2 h3 => by
    have h4 : u L a x ≠ 0 := fun h0 => by
      rw [h0, zero_sub, norm_neg, norm_one] at h2
      exact absurd (h2.trans_le (min_le_left _ _)) (lt_irrefl _)
    rw [hx (hKD h1) h4]; exact h3.trans_le (min_le_right _ _)⟩

/-- At almost every point no factor q_l vanishes. -/
theorem Inputs.good (I : Inputs 𝔉 s p α e P r ω q F U μ₀ μ₁) (L : ℕ) (a : Ω L) : ∀ᵐ x : ℝ × ℝ, NV s (eta0 α) (q L a) (wp x) := by
  filter_upwards [ae_wp (NV_countable (I.line L a) (Qplane_zeros (r L a)))] with x hx
  exact not_not.1 hx

/-- C_*/h_0 → 0 for the sums at κ = 0, from Proposition 3.2 at the last level. -/
theorem van_C [∀ L, DiscreteMeasurableSpace (Ω L)] (hl : ∀ L a, Line s (eta0 α) (Qplane (r L a)) (ω L a) (q L a))
    (hF : ∀ L a, HolExt (e.h Complex.sinh Complex.cosh (eta0 α) L) (Qplane (r L a)) (π*α) {0} (F L a))
    (h32 : ProbZero P (Str s) fun L a w => F L a 1 s w / e.h Complex.sinh Complex.cosh (eta0 α) L 0 w) (hs : 1 < s)
    (h𝔉 : 𝔉 ≤ atTop) : Van 𝔉 (Dom s) P fun L a x =>
      ω L a / hK e s (eta0 α) L 0 0 (wp x) * FK s (eta0 α) (q L a) (hK e s (eta0 α) L) 1 s 0 (wp x) := by
  have bω : LocB (Dom s) fun L a (_ : ℝ × ℝ) => ω L a := fun K _ _ => ⟨1, fun L a x _ => (hl L a).ω_norm.le⟩
  refine ((Van.of_prob h𝔉 h32 wp_cont (wp_maps s)).bmul bω).congr (Eventually.of_forall fun L a => ?_)
  filter_upwards [ae_wp (NV_countable (hl L a) (Qplane_zeros (r L a)))] with x h1 hx
  rw [← ((hl L a).F_eq hs.le rfl (hF L a) (wp_mem.2 hx).2 (not_not.1 h1) hs).self_of_nhds, hK_zero]
  ring

/-- **p_s → 1** by (3.11) and Proposition 3.2 at the last level (11_resonance.tex:258-259), along lengths for which the multiplier
is constant. -/
theorem van_ps [∀ L, DiscreteMeasurableSpace (Ω L)] (hl : ∀ L a, Line s (eta0 α) (Qplane (r L a)) (ω L a) (q L a))
    (hF : ∀ L a, HolExt (e.h Complex.sinh Complex.cosh (eta0 α) L) (Qplane (r L a)) (π*α) {0} (F L a))
    (h32 : ProbZero P (Str s) fun L a w => F L a 1 s w / e.h Complex.sinh Complex.cosh (eta0 α) L 0 w) (hs : 1 < s)
    (hα : (s:ℝ) * α = p) (hη : Complex.sinh (eta0 α) ≠ 0) (h𝔉 : 𝔉 ≤ atTop) {k : ℕ}
    (hm : ∀ᶠ L in 𝔉, mult e s p (eta0 α) L = mult e s p (eta0 α) k) :
    Van 𝔉 (Dom s) P fun L a x => psE e s (eta0 α) L (q L a) (wp x) - 1 := by
  have hp := eta0_per hα
  have reg : ∀ x ∈ Dom s, Reg (eta0 α) (wp x) := fun x hx => ⟨⟨π*α, rfl⟩, hη, (wp_mem.2 hx).2⟩
  have m0 : ∀ x ∈ Dom s, mult e s p (eta0 α) k (wp x) ≠ 0 := fun x hx => mult_ne e p (reg x hx) k
  have cm : ContinuousOn (fun x => mult e s p (eta0 α) k (wp x)) (Dom s) := fun x hx =>
    (ContinuousAt.comp (f := wp) (mult_an e p (reg x hx) k).continuousAt wp_cont.continuousAt).continuousWithinAt
  have vC := van_C hl hF h32 hs h𝔉
  have b1 : LocB (Dom s) fun L (_ : Ω L) x => (mult e s p (eta0 α) k (wp x))⁻¹ := LocB.of_cont (cm.inv₀ m0)
  refine ((vC.add (vC.bmul b1)).add (vC.mul (vC.bmul b1))).congr (hm.mono fun L hL a => ?_)
  filter_upwards [ae_wp (NV_countable (hl L a) (Qplane_zeros (r L a)))] with x h0 hx
  have h1 := not_not.1 h0
  have b := (hl L a).branch (e := e) (L := L) hs.le hp (reg x hx) h1
  have g := fun i j (hj : j ≤ s+1) => isF_FK (i := i) b hj fun l hl => h1 l ((Finset.mem_Icc.1 hl).2.trans hj)
  have h2 := b.pS_eq (mult_ne e p (reg x hx) L) (g 0 s (by omega)) (g 1 (s+1) le_rfl) (g 1 s (by omega)) (g 0 (s+1) le_rfl)
  have h3 := b.h_ne
  have h4 := b.h_s
  rw [hL] at h4
  unfold psE
  rw [h2, h4]
  have h5 := m0 x hx
  field_simp
  ring

/-- **The limits of the terms of (5.15) for the eigenvalues** (11_resonance.tex:172-183), along lengths for which the multiplier
is constant. -/
theorem Inputs.terms [∀ L, DiscreteMeasurableSpace (Ω L)] [∀ L, Countable (Ω L)] [∀ L, IsProbabilityMeasure (P L)]
    (I : Inputs 𝔉 s p α e P r ω q F U μ₀ μ₁) (hs : 1 < s) (hα : (s:ℝ) * α = p) (hη : Complex.sinh (eta0 α) ≠ 0)
    (cU : ContinuousOn U (Str s)) (c₀ : ContinuousOn μ₀ (Str s)) (c₁ : ContinuousOn μ₁ (Str s))
    [𝔉.IsCountablyGenerated] (h𝔉 : 𝔉 ≤ atTop) {k : ℕ} (hm : ∀ᶠ L in 𝔉, mult e s p (eta0 α) L = mult e s p (eta0 α) k) :
    Terms 𝔉 (Dom s) P (fun L => ((e.r*L : ℕ) : ℝ)) (fun L a x => psE e s (eta0 α) L (q L a) (wp x))
      (fun L a x => M1 e s (eta0 α) L (ω L a) (q L a) (wp x)) (fun L _ x => logDeriv (hK e s (eta0 α) L 0 0) (wp x))
      (fun L _ x => lamE s (hK e s (eta0 α) L) (wp x))
      (fun L a x => ω L a / hK e s (eta0 α) L 0 0 (wp x) *
        deriv (FK s (eta0 α) (q L a) (hK e s (eta0 α) L) 1 s 0) (wp x))
      (fun L a x => ω L a / hK e s (eta0 α) L 0 0 (wp x) * FK s (eta0 α) (q L a) (hK e s (eta0 α) L) 1 s 0 (wp x))
      (fun L a x => usE e s (eta0 α) L (q L a) (wp x))
      (fun x => mult e s p (eta0 α) k (wp x)) (fun x => jW (wp x)) (fun x => U (wp x)) (fun x => μ₀ (wp x))
      (fun x => μ₁ (wp x)) := by
  have hp := eta0_per hα
  have reg : ∀ x ∈ Dom s, Reg (eta0 α) (wp x) := fun x hx => ⟨⟨π*α, rfl⟩, hη, (wp_mem.2 hx).2⟩
  have regS : ∀ w ∈ Str s, Reg (eta0 α) w := fun w hw => ⟨⟨π*α, rfl⟩, hη, hw.2⟩
  have n8 : Tendsto (fun L => ((e.r*L : ℕ) : ℝ)) 𝔉 atTop := tendsto_natCast_atTop_atTop.comp (e.tendsto_rL.mono_left h𝔉)
  have ct : ∀ {f : ℂ → ℂ}, ContinuousOn f (Str s) → ContinuousOn (fun x => f (wp x)) (Dom s) := fun hf =>
    hf.comp wp_cont.continuousOn (wp_maps s)
  have cm : ContinuousOn (fun x => mult e s p (eta0 α) k (wp x)) (Dom s) :=
    ct fun w hw => (mult_an e p (regS w hw) k).continuousAt.continuousWithinAt
  have cj : ContinuousOn (fun x => jW (wp x)) (Dom s) := ct fun w hw => (jW_cont hw.2).continuousWithinAt
  -- J_h
  have vJ : Van 𝔉 (Dom s) P fun L _ x => logDeriv (hK e s (eta0 α) L 0 0) (wp x) / (((e.r*L : ℕ) : ℝ) : ℂ) - jW (wp x) := by
    refine (Van.of_div (LocB.of_cont (ct fun w hw => (c₀_log_cont e (regS w hw)).continuousWithinAt)) n8).congr ?_
    filter_upwards [n8.eventually_gt_atTop 0] with L hL a
    refine ae_of_all _ fun x hx => ?_
    have h0 : (((e.r*L : ℕ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hL.ne'
    rw [Jh_eq e (reg x hx), Complex.ofReal_natCast]
    rw [Complex.ofReal_natCast] at h0
    field_simp
    ring
  -- C/h and its derivative
  have df : ∀ L a, DifferentiableOn ℂ (fun w => F L a 1 s w / e.h Complex.sinh Complex.cosh (eta0 α) L 0 w) (Str s) :=
    fun L a w hw =>
      ((((I.hol L a).hol 1 s hs).differentiableAt ((open_off isClosed_singleton).mem_nhds (by simpa using hw.2))).fun_div
        (hK_diff e s (regS w hw) L 0) (by rw [← hK_zero e s]; exact hK_ne e (regS w hw) L 0)).differentiableWithinAt
  have vf' := Van.of_prob h𝔉 (prob_deriv (Str_open s) df I.small) wp_cont (wp_maps s)
  have vC := van_C I.line I.hol I.small hs h𝔉
  -- p_s
  have vp := van_ps I.line I.hol I.small hs hα hη h𝔉 hm
  refine ⟨vp, ?_, vJ, ?_, ?_, vC, ?_, cm, cj, ct cU, ct c₀, ct c₁⟩
  · -- (5.18)
    refine Van.of_mean (Dom_open s).measurableSet (fun L a => aemeas_of_cont ?_) ?_
    · filter_upwards [I.good L a] with x h1 hx
      have hn := (Str_open s).mem_nhds (wp_mem.2 hx)
      have c2 := ContinuousAt.comp (f := wp) ((I.line L a).M1_cont (e := e) (L := L) hs.le hp (reg x hx) h1) wp_cont.continuousAt
      have c3 : ContinuousAt (fun x => mult e s p (eta0 α) k (wp x) * μ₀ (wp x) + μ₁ (wp x)) x :=
        ((cm.mul (ct c₀)).add (ct c₁)).continuousAt ((Dom_open s).mem_nhds hx)
      exact (c2.div_const _).sub c3
    · filter_upwards [I.first] with x h1 hx
      refine (h1 hx).congr' (hm.mono fun L hL => lintegral_congr fun a => ?_)
      rw [hL, Complex.ofReal_natCast]
  · -- λ_∂
    refine (Van.of_div (LocB.of_cont (ct fun w hw => (lamB_cont (s := s) e (regS w hw)).continuousWithinAt)) n8).congr
      (Eventually.of_forall fun L a => ae_of_all _ fun x hx => ?_)
    rw [lam_eq e hs.le hp (reg x hx)]
  · -- C'/(rL h)
    have b1 : LocB (Dom s) fun L a (_ : ℝ × ℝ) => ω L a / (((e.r*L : ℕ) : ℝ) : ℂ) := fun K _ _ => ⟨1, fun L a x _ => by
      rw [norm_div, (I.line L a).ω_norm, Complex.norm_real, Real.norm_natCast, one_div]
      exact Nat.cast_inv_le_one _⟩
    refine ((vf'.bmul b1).add ((vJ.mul vC).add (vC.bmul (LocB.of_cont cj)))).congr (Eventually.of_forall fun L a => ?_)
    filter_upwards [I.good L a] with x h1 hx
    have h2 := (I.line L a).F_eq (e := e) (L := L) hs.le rfl (I.hol L a) (reg x hx).re h1 hs
    have h3 := hK_ne (s := s) e (reg x hx) L 0
    rw [hK_zero] at h3 ⊢
    have h4 := ((I.hol L a).hol 1 s hs).differentiableAt ((open_off isClosed_singleton).mem_nhds (by simpa using (reg x hx).re))
    rw [deriv_fun_div h4 (hK_diff e s (reg x hx) L 0) h3, ← Filter.EventuallyEq.deriv_eq h2, ← h2.self_of_nhds, logDeriv_apply]
    field_simp
    ring
  · -- B_* A'/(h h_s)
    have v2 := Van.of_prob h𝔉 I.split wp_cont (wp_maps s)
    refine Van.of_ne vp ((v2.add (vp.mul v2)).add (vp.bmul (LocB.of_cont (ct cU)))) (Eventually.of_forall fun L a => ?_)
    filter_upwards [I.good L a] with x h1 hx h5
    have h2 := (I.line L a).F_eq (e := e) (L := L) hs.le rfl (I.hol L a) (reg x hx).re h1 (show 0 < s by omega)
    have h6 : FK s (eta0 α) (q L a) (hK e s (eta0 α) L) 0 s 0 (wp x) ≠ 0 := fun h0 => h5 (by
      unfold psE pS; rw [h0, zero_mul, smul_zero])
    rw [logDeriv_apply, Filter.EventuallyEq.deriv_eq h2, h2.self_of_nhds, Complex.ofReal_natCast]
    unfold psE usE pS uS
    simp only [smul_eq_mul]
    field_simp
    ring

/-- **(5.16)** at almost every w: N_* = (1-m) p_s P with P(w) = Q'(w-η₀)/Q(w-η₀). -/
theorem Inputs.ident (I : Inputs 𝔉 s p α e P r ω q F U μ₀ μ₁) (hs : 1 < s) (hα : (s:ℝ) * α = p) (hη : Complex.sinh (eta0 α) ≠ 0)
    (L : ℕ) (a : Ω L) : ∀ᵐ x : ℝ × ℝ, x ∈ Dom s →
      psE e s (eta0 α) L (q L a) (wp x) * (M1 e s (eta0 α) L (ω L a) (q L a) (wp x) -
          ((1 + mult e s p (eta0 α) L (wp x)) * logDeriv (hK e s (eta0 α) L 0 0) (wp x) / 2 + lamE s (hK e s (eta0 α) L) (wp x)) -
          ω L a / hK e s (eta0 α) L 0 0 (wp x) * deriv (FK s (eta0 α) (q L a) (hK e s (eta0 α) L) 1 s 0) (wp x)) +
        usE e s (eta0 α) L (q L a) (wp x) *
          (1 + ω L a / hK e s (eta0 α) L 0 0 (wp x) * FK s (eta0 α) (q L a) (hK e s (eta0 α) L) 1 s 0 (wp x)) =
      (1 - mult e s p (eta0 α) L (wp x)) * psE e s (eta0 α) L (q L a) (wp x) *
        logDeriv (Qplane (r L a)) (wp x - eta0 α) := by
  filter_upwards [I.good L a] with x h1 hx
  have reg : Reg (eta0 α) (wp x) := ⟨⟨π*α, rfl⟩, hη, (wp_mem.2 hx).2⟩
  have h2 := N_star_sum ((I.line L a).branch (e := e) (L := L) hs.le (eta0_per hα) reg h1) h1
  have h3 : logDeriv (q L a 0) (wp x) = logDeriv (Qplane (r L a)) (wp x - eta0 α) := by
    have h4 : q L a 0 = fun v => Qplane (r L a) (v - eta0 α) := funext (I.line L a).zero
    rw [logDeriv_apply, logDeriv_apply, h4, deriv_comp_sub_const]
  rw [h3] at h2
  unfold Nst at h2
  simp only [smul_eq_mul, mul_one] at h2
  exact h2

section Limits
variable [∀ L, DiscreteMeasurableSpace (Ω L)] [∀ L, Countable (Ω L)] [∀ L, IsProbabilityMeasure (P L)]

/-- **(5.20), eq:sum.**  The chain with free ends has m = 1 and N_* = 0, hence μ_0 + μ_s = j - U with j = φ'/φ. -/
theorem Inputs.sum {ω : ∀ L, Ω L → ℂ} (I : Inputs atTop s p α (.op 0 0) P r ω q F U μ₀ μ₁) (hs : 1 < s) (hα : (s:ℝ) * α = p)
    (hη : Complex.sinh (eta0 α) ≠ 0) (cU : ContinuousOn U (Str s)) (c₀ : ContinuousOn μ₀ (Str s))
    (c₁ : ContinuousOn μ₁ (Str s)) {w : ℂ} (hw : w ∈ Str s) : μ₀ w + μ₁ w = jW w - U w := by
  obtain ⟨x, rfl⟩ := exists_wp w
  have m1 : ∀ x ∈ Dom s, ∀ L, mult (.op 0 0) s p (eta0 α) L (wp x) = 1 := fun x hx L =>
    mult_free ⟨⟨π*α, rfl⟩, hη, (wp_mem.2 hx).2⟩ p L
  refine (I.terms hs hα hη cU c₀ c₁ le_rfl (k := 0) (Eventually.of_forall fun L => rfl)).sum_rule (Dom_open s)
    (fun x hx => m1 x hx 0) (Eventually.of_forall fun L a => (I.ident hs hα hη L a).mono fun x h1 hx => ?_) (wp_mem.1 hw)
  have h2 := h1 hx
  rw [m1 x hx L] at h2
  rw [m1 x hx 0, h2]
  ring

/-- **(5.21) and (5.23) off resonance.**  Along lengths for which the multiplier m is constant and not identically one,
(rL)⁻¹ Q'(w-η₀)/Q(w-η₀) → 𝒫(w) = (U + μ_s - μ_0)/2 in measure on compact subsets of |y| < π/s, x ≠ 0. -/
theorem Inputs.off_resonance (I : Inputs 𝔉 s p α e P r ω q F U μ₀ μ₁) (hs : 1 < s) (hα : (s:ℝ) * α = p) (hc : IsCoprime p (s:ℤ))
    (hη : Complex.sinh (eta0 α) ≠ 0) (cU : ContinuousOn U (Str s)) (c₀ : ContinuousOn μ₀ (Str s)) (c₁ : ContinuousOn μ₁ (Str s))
    (h20 : ∀ w ∈ Str s, μ₀ w + μ₁ w = jW w - U w) [𝔉.IsCountablyGenerated] (h𝔉 : 𝔉 ≤ atTop) {k : ℕ}
    (hm : ∀ᶠ L in 𝔉, mult e s p (eta0 α) L = mult e s p (eta0 α) k) (hr : ¬ Resonant e s p (eta0 α) k) :
    Van 𝔉 (Dom s) P fun L a x => logDeriv (Qplane (r L a)) (wp x - eta0 α) / (((e.r*L : ℕ) : ℝ) : ℂ) -
      (U (wp x) + μ₁ (wp x) - μ₀ (wp x)) / 2 := by
  refine (I.terms hs hα hη cU c₀ c₁ h𝔉 hm).off_resonance (fun x hx => h20 _ (wp_mem.2 hx)) (fun x hx h1 => hr ?_)
    (hm.mono fun L hL a => (I.ident hs hα hη L a).mono fun x h1 hx => ?_)
  · exact (mult_eq_one_iff e hs.le (eta0_per hα) hc ⟨⟨π*α, rfl⟩, hη, (wp_mem.2 hx).2⟩ k).1 h1
  · rw [← hL]; exact h1 hx

end Limits

/-! ### The two parity classes -/

/-- The lengths of parity k. -/
def Par (k : ℕ) : Filter ℕ := atTop ⊓ 𝓟 {L | L % 2 = k}

instance (k : ℕ) : (Par k).IsCountablyGenerated := by unfold Par; infer_instance

theorem Par_le (k : ℕ) : Par k ≤ atTop := inf_le_left

theorem Par_sup : Par 0 ⊔ Par 1 = atTop := by
  unfold Par
  rw [← inf_sup_left, sup_principal]
  have : {L : ℕ | L % 2 = 0} ∪ {L | L % 2 = 1} = univ := eq_univ_of_forall fun L => Nat.mod_two_eq_zero_or_one L
  rw [this, principal_univ, inf_top_eq]

/-- The multiplier (2.4) depends on the length only through its parity. -/
theorem mult_mod (e : Ends) (s : ℕ) (p : ℤ) (η₀ : ℂ) (L : ℕ) : mult e s p η₀ L = mult e s p η₀ (L % 2) := by
  cases e with
  | per tw htw =>
    funext w
    change (tw^s)⁻¹ * ((-1:ℂ)^p)^L = (tw^s)⁻¹ * ((-1:ℂ)^p)^(L%2)
    congr 1
    conv_lhs => rw [← Nat.div_add_mod L 2, pow_add, pow_mul, sq, neg_one_zpow_sq, one_pow, one_mul]
  | op gm gp => rfl

theorem mult_par (e : Ends) (s : ℕ) (p : ℤ) (η₀ : ℂ) (k : ℕ) : ∀ᶠ L in Par k, mult e s p η₀ L = mult e s p η₀ k := by
  filter_upwards [mem_inf_of_right (mem_principal_self {L : ℕ | L % 2 = k})] with L hL
  rw [mult_mod, show L % 2 = k from hL]

/-- sinh η₀ ≠ 0 for α = p/s in lowest terms, s ≥ 2. -/
theorem sinh_eta0 (hs : 1 < s) (hα : (s:ℝ) * α = p) (hc : IsCoprime p (s:ℤ)) : Complex.sinh (eta0 α) ≠ 0 := by
  unfold eta0
  rw [Complex.sinh_mul_I, ← Complex.ofReal_sin]
  refine mul_ne_zero (Complex.ofReal_ne_zero.2 fun h0 => ?_) Complex.I_ne_zero
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h0
  have h1 : (n:ℝ) = α := mul_right_cancel₀ Real.pi_ne_zero (by rw [hn]; ring)
  have h2 : p = s * n := by
    have h3 : (p:ℝ) = ((s * n : ℤ) : ℝ) := by push_cast; rw [h1, hα]
    exact_mod_cast h3
  have h3 : IsUnit (s:ℤ) := hc.symm.isUnit_of_dvd' (dvd_refl _) ⟨n, h2⟩
  have h4 := Int.isUnit_iff_natAbs_eq.1 h3
  simp at h4
  omega

/-- (5.23) in the form used by the theorems on the roots. -/
theorem limitDp_of_van [∀ L, DiscreteMeasurableSpace (Ω L)] {N : ℕ → ℝ} {Q : ∀ L, Ω L → ℂ → ℂ}
    (hz : ∀ L a, {v | Q L a v = 0}.Countable) {Pc : ℝ → ℝ → ℂ}
    (h : Van atTop (Dom s) P fun L a x => logDeriv (Q L a) (wp x - eta0 α) / (N L : ℂ) - Pc x.1 x.2) {t : ℝ}
    (ht : t ≤ π / s) : Ang.LimitDp α t Pc P N Q := by
  intro K hK hKt ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h K hK (fun x hx => ⟨(hKt x hx).1.trans_le ht, (hKt x hx).2⟩) ε hε) (fun L => zero_le) fun L => ?_
  refine lintegral_mono fun a => measure_mono_ae ?_
  filter_upwards [ae_wp ((hz L a).preimage (sub_left_injective (b := eta0 α)))] with x h1 h2
  refine ⟨h2.1, not_lt.1 fun h3 => h2.2 ⟨h1, ?_⟩⟩
  rwa [div_eq_mul_inv, mul_comm] at h3

end Chains

#print axioms van_ps
#print axioms Inputs.terms
#print axioms Inputs.ident
#print axioms Inputs.sum
#print axioms Inputs.off_resonance
#print axioms limitDp_of_van
end XXZ.AnnalsGibbs.TBA.Res
