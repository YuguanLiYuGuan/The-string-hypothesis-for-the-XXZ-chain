import AnnalsGibbs.ClaudeTBASegm
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
Lemma 5.4 (11_resonance.tex:35-85): the variation of the anisotropy at α = p/s.

The anisotropy is η(κ) = η₀ + κ/(2s) with 2sη₀ = 2πip.  At a fixed length and a fixed point w the Baxter polynomial
q_κ(v) = Q_κ(v-η) and the edge factors h_{l,κ}(v) are holomorphic in (κ,v), and q_κ(v + 2sη₀) = ω_* q_κ(v) with ω_*² = 1.
The four functions A = F_{0s}, B_* = F_{1,s+1}, C = F_{1s}, D = F_{0,s+1} are holomorphic near (0,w) and equal to the sums
(eq:finite) wherever no factor q_l of the sum vanishes (`IsF`).  M_κ, λ_∂ and N_* are defined as in (5.14) and (5.15).

* `M_zero`: M_0 = 1 + m, where h_s(w) = m h(w).
* `N_star`: N_* = (1-m) p_s P with P = q_0'/q_0 and p_s = A B_*/(h h_s), (5.16).  Only q_0(w) ≠ 0 and h(w) ≠ 0 are used, A may
  vanish.
* `Branch.pS_eq`: (3.11), p_s = (1 + ω_* C/h)(1 + ω_* C/h_s).
* `Family.M_zero`, `Family.N_star`, `Family.N_star_zero`: the same for the operators.  If they have common eigenvectors ψ_i(κ)
  which are differentiable in κ and span the space at κ = 0, then M_0 = (1+m) I, the operator N_* is diagonal in the basis ψ_i(0)
  with the eigenvalues (5.16), and N_* = 0 at resonance, m = 1.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Filter Set Metric
open scoped Topology

namespace XXZ.AnnalsGibbs.TBA.Res
open Seg

/-! ### Definitions -/

/-- η(κ) = η₀ + κ/(2s). -/
def etaK (s : ℕ) (η₀ κ : ℂ) : ℂ := η₀ + κ / (2*s)

/-- The sum (eq:finite) at the anisotropy η(κ): F_ij = q_i q_j Σ_{i≤l<j} h_l/(q_l q_{l+1}) with q_l = q_κ(v + 2lη(κ)). -/
def FK (s : ℕ) (η₀ : ℂ) (q : ℂ → ℂ → ℂ) (h : ℕ → ℂ → ℂ → ℂ) (i j : ℕ) (κ v : ℂ) : ℂ :=
  Fu (fun l => h l κ v) (fun l => q κ (v + 2*l*etaK s η₀ κ)) i j

/-- The branch of √(h_κ(w) h_κ(w-κ)) that starts at h(w). -/
def rootH (h₀ : ℂ → ℂ → ℂ) (w κ : ℂ) : ℂ := h₀ 0 w * ((h₀ κ w * h₀ κ (w-κ)) / (h₀ 0 w)^2) ^ ((2:ℕ)⁻¹ : ℂ)

/-- λ_∂ of (5.14), the coefficient of κ in h_{s,κ}(w-κ)/h_κ(w). -/
def lamE (s : ℕ) (h : ℕ → ℂ → ℂ → ℂ) (w : ℂ) : ℂ := deriv (fun κ => h s κ (w-κ) / h 0 κ w) 0

section Alg
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸]

/-- M_κ = (D_κ(w-κ) - C_κ(w-κ))/(ω_* √(h_κ(w)h_κ(w-κ))) of (5.14). -/
def MK (ω : ℂ) (h₀ : ℂ → ℂ → ℂ) (C D : ℂ → ℂ → 𝔸) (w κ : ℂ) : 𝔸 := (ω * rootH h₀ w κ)⁻¹ • (D κ (w-κ) - C κ (w-κ))

/-- p = A B_*/(h h_s) of (5.15). -/
def pS (s : ℕ) (h : ℕ → ℂ → ℂ → ℂ) (A B : ℂ → ℂ → 𝔸) (w : ℂ) : 𝔸 := (h 0 0 w * h s 0 w)⁻¹ • (A 0 w * B 0 w)

/-- U = B_* A'/(h h_s) of (5.15). -/
def uS (s : ℕ) (h : ℕ → ℂ → ℂ → ℂ) (A B : ℂ → ℂ → 𝔸) (w : ℂ) : 𝔸 := (h 0 0 w * h s 0 w)⁻¹ • (B 0 w * deriv (A 0) w)

/-- N_* = p (M_1' - (1+m)J_h/2 - λ_∂ - ω_* C'/h) + U (1 + ω_* C/h) of (5.15), with J_h = h'/h and M_1' the coefficient of κ
in M_κ. -/
def Nst (s : ℕ) (ω m : ℂ) (h : ℕ → ℂ → ℂ → ℂ) (A B C D : ℂ → ℂ → 𝔸) (w : ℂ) : 𝔸 :=
  pS s h A B w * (deriv (MK ω (h 0) C D w) 0 - ((1+m) * logDeriv (h 0 0) w / 2 + lamE s h w) • (1:𝔸)
      - (ω / h 0 0 w) • deriv (C 0) w) +
    uS s h A B w * (1 + (ω / h 0 0 w) • C 0 w)

end Alg

/-- The data of Section 5.3 at a fixed length and a point w.  The functions q_κ(v) and h_{l,κ}(v) are holomorphic in both
variables near κ = 0, q_κ(v + 2sη₀) = ω_* q_κ(v) with ω_*² = 1, q_0(w) ≠ 0, h(w) ≠ 0 and h_s(w) = m h(w). -/
structure Branch (s : ℕ) (η₀ ω m : ℂ) (q : ℂ → ℂ → ℂ) (h : ℕ → ℂ → ℂ → ℂ) (w : ℂ) : Prop where
  one_le : 1 ≤ s
  sq : ω * ω = 1
  per : ∀ᶠ κ in 𝓝 (0:ℂ), ∀ v, q κ (v + 2*s*η₀) = ω * q κ v
  holq : ∀ v, AnalyticAt ℂ (fun x : ℂ × ℂ => q x.1 x.2) (0, v)
  holh : ∀ l ≤ s, AnalyticAt ℂ (fun x : ℂ × ℂ => h l x.1 x.2) (0, w)
  q_ne : q 0 w ≠ 0
  h_ne : h 0 0 w ≠ 0
  h_s : h s 0 w = m * h 0 0 w

/-- F is the function F_ij near (0,w): it is holomorphic in (κ,v) and equal to the sum (eq:finite) wherever no factor q_l
of the sum vanishes. -/
def IsF (s : ℕ) (η₀ : ℂ) (q : ℂ → ℂ → ℂ) (h : ℕ → ℂ → ℂ → ℂ) (w : ℂ) (i j : ℕ) (F : ℂ → ℂ → ℂ) : Prop :=
  AnalyticAt ℂ (fun x : ℂ × ℂ => F x.1 x.2) (0, w) ∧
  ∀ᶠ x : ℂ × ℂ in 𝓝 (0, w), (∀ l ∈ Finset.Icc i j, q x.1 (x.2 + 2*l*etaK s η₀ x.1) ≠ 0) → F x.1 x.2 = FK s η₀ q h i j x.1 x.2

/-! ### Two tools -/

section Tools
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The derivative along a curve κ ↦ (κ, g κ). -/
theorem curve {f : ℂ → ℂ → E} {w c : ℂ} {g : ℂ → ℂ} (hf : DifferentiableAt ℂ (fun x : ℂ × ℂ => f x.1 x.2) (0, w))
    (hg : HasDerivAt g c 0) (g0 : g 0 = w) :
    HasDerivAt (fun κ => f κ (g κ)) (deriv (fun κ => f κ w) 0 + c • deriv (f 0) w) 0 := by
  have h1 := hf.hasFDerivAt
  set f' := fderiv ℂ (fun x : ℂ × ℂ => f x.1 x.2) (0, w)
  have h2 : ∀ (k : ℂ → ℂ) (d : ℂ), HasDerivAt k d 0 → k 0 = w → HasDerivAt (fun κ => f κ (k κ)) (f' (1, d)) 0 := fun k d hk hk0 =>
    HasFDerivAt.comp_hasDerivAt_of_eq (f := fun κ => (κ, k κ)) (0:ℂ) h1 ((hasDerivAt_id (0:ℂ)).prodMk hk) (by rw [hk0])
  have h3 : HasDerivAt (f 0) (f' (0, 1)) w :=
    HasFDerivAt.comp_hasDerivAt_of_eq (f := fun v => ((0:ℂ), v)) w h1 ((hasDerivAt_const w (0:ℂ)).prodMk (hasDerivAt_id w)) rfl
  have h4 := h2 (fun _ => w) 0 (hasDerivAt_const _ _) rfl
  rw [h4.deriv, h3.deriv]
  convert h2 g c hg g0 using 1
  rw [← f'.map_smul, ← map_add]
  congr 1
  simp

/-- Two functions, continuous near a point, that agree off the zeros of a holomorphic function agree near the point. -/
theorem agree {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {x₀ : X} {g : X → ℂ} {F₁ F₂ : X → E}
    (hg : AnalyticAt ℂ g x₀) (h0 : ∃ᶠ x in 𝓝 x₀, g x ≠ 0) (h1 : ∀ᶠ x in 𝓝 x₀, ContinuousAt F₁ x)
    (h2 : ∀ᶠ x in 𝓝 x₀, ContinuousAt F₂ x) (h : ∀ᶠ x in 𝓝 x₀, g x ≠ 0 → F₁ x = F₂ x) : ∀ᶠ x in 𝓝 x₀, F₁ x = F₂ x := by
  obtain ⟨r, hr, ha⟩ := hg.exists_ball_analyticOnNhd
  filter_upwards [ball_mem_nhds x₀ hr, h1, h2, h.eventually_nhds] with x hx c1 c2 h3
  have h4 : ∃ᶠ y in 𝓝 x, g y ≠ 0 := by
    intro h5
    have h6 := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_ball x₀ r).isPreconnected hx
      (h5.mono fun y hy => not_not.1 hy)
    exact h0 (by filter_upwards [ball_mem_nhds x₀ hr] with y hy using not_not.2 (h6 hy))
  have : NeBot (𝓝 x ⊓ 𝓟 {y | g y ≠ 0}) := frequently_mem_iff_neBot.1 h4
  have t1 : Tendsto F₁ (𝓝 x ⊓ 𝓟 {y | g y ≠ 0}) (𝓝 (F₁ x)) := c1.tendsto.mono_left inf_le_left
  have t2 : Tendsto F₂ (𝓝 x ⊓ 𝓟 {y | g y ≠ 0}) (𝓝 (F₂ x)) := c2.tendsto.mono_left inf_le_left
  refine tendsto_nhds_unique t1 (t2.congr' ?_)
  filter_upwards [mem_inf_of_left h3, mem_inf_of_right (mem_principal_self {y | g y ≠ 0})] with y h5 h6
  exact (h5 h6).symm

end Tools

/-! ### The scalar identities -/

variable {s : ℕ} {η₀ ω m w : ℂ} {q : ℂ → ℂ → ℂ} {h : ℕ → ℂ → ℂ → ℂ}

theorem etaK_zero : etaK s η₀ 0 = η₀ := by simp [etaK]

theorem etaK_mul (hs : 1 ≤ s) (κ : ℂ) : 2*s*etaK s η₀ κ = 2*s*η₀ + κ := by
  have : (s:ℂ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
  unfold etaK; field_simp

/-- The first summand of (eq:finite) separated: A q_1 = ω_* h q(v+κ) + C q. -/
theorem sum_A (hs : 1 ≤ s) {κ v : ℂ} (per : ∀ v, q κ (v + 2*s*η₀) = ω * q κ v) (h0 : q κ v ≠ 0)
    (h1 : q κ (v + 2*etaK s η₀ κ) ≠ 0) :
    FK s η₀ q h 0 s κ v * q κ (v + 2*etaK s η₀ κ) = ω * h 0 κ v * q κ (v+κ) + FK s η₀ q h 1 s κ v * q κ v := by
  have e0 : v + 2*((0:ℕ):ℂ)*etaK s η₀ κ = v := by push_cast; ring
  have e1 : v + 2*((1:ℕ):ℂ)*etaK s η₀ κ = v + 2*etaK s η₀ κ := by push_cast; ring
  have es : q κ (v + 2*(s:ℂ)*etaK s η₀ κ) = ω * q κ (v+κ) := by rw [etaK_mul hs, ← per]; congr 1; ring
  unfold FK Fu
  rw [sum_first _ (show 0 < s from hs)]
  unfold Yr
  beta_reduce
  rw [Nat.zero_add, e0, e1, es]
  field_simp

/-- The last summand of (eq:finite) separated: D q(v+κ) = ω_* h_s q + A q_1(v+κ). -/
theorem sum_D (hs : 1 ≤ s) (hω : ω * ω = 1) {κ v : ℂ} (per : ∀ v, q κ (v + 2*s*η₀) = ω * q κ v) (h0 : q κ (v+κ) ≠ 0)
    (h1 : q κ (v + κ + 2*etaK s η₀ κ) ≠ 0) :
    FK s η₀ q h 0 (s+1) κ v * q κ (v+κ) =
      ω * h s κ v * q κ v + FK s η₀ q h 0 s κ v * q κ (v + κ + 2*etaK s η₀ κ) := by
  have hω0 : ω ≠ 0 := fun e => by simp [e] at hω
  have e0 : v + 2*((0:ℕ):ℂ)*etaK s η₀ κ = v := by push_cast; ring
  have es : q κ (v + 2*(s:ℂ)*etaK s η₀ κ) = ω * q κ (v+κ) := by rw [etaK_mul hs, ← per]; congr 1; ring
  have es1 : q κ (v + 2*((s+1:ℕ):ℂ)*etaK s η₀ κ) = ω * q κ (v + κ + 2*etaK s η₀ κ) := by
    rw [← per]; congr 1; push_cast; linear_combination etaK_mul (η₀ := η₀) hs κ
  unfold FK Fu
  rw [sum_last _ (Nat.zero_le s)]
  unfold Yr
  beta_reduce
  rw [e0, es, es1]
  field_simp
  linear_combination (h s κ v * q κ v) * (-hω)

/-- The last summand of (eq:finite) separated in B_*: B_* q(v+κ) = ω_* h_s q_1 + C q_1(v+κ). -/
theorem sum_B (hs : 1 ≤ s) (hω : ω * ω = 1) {κ v : ℂ} (per : ∀ v, q κ (v + 2*s*η₀) = ω * q κ v) (h0 : q κ (v+κ) ≠ 0)
    (h1 : q κ (v + κ + 2*etaK s η₀ κ) ≠ 0) :
    FK s η₀ q h 1 (s+1) κ v * q κ (v+κ) =
      ω * h s κ v * q κ (v + 2*etaK s η₀ κ) + FK s η₀ q h 1 s κ v * q κ (v + κ + 2*etaK s η₀ κ) := by
  have hω0 : ω ≠ 0 := fun e => by simp [e] at hω
  have e1 : v + 2*((1:ℕ):ℂ)*etaK s η₀ κ = v + 2*etaK s η₀ κ := by push_cast; ring
  have es : q κ (v + 2*(s:ℂ)*etaK s η₀ κ) = ω * q κ (v+κ) := by rw [etaK_mul hs, ← per]; congr 1; ring
  have es1 : q κ (v + 2*((s+1:ℕ):ℂ)*etaK s η₀ κ) = ω * q κ (v + κ + 2*etaK s η₀ κ) := by
    rw [← per]; congr 1; push_cast; linear_combination etaK_mul (η₀ := η₀) hs κ
  unfold FK Fu
  rw [sum_last _ hs]
  unfold Yr
  beta_reduce
  rw [e1, es, es1]
  field_simp
  linear_combination (h s κ v * q κ (v + 2*etaK s η₀ κ)) * (-hω)

namespace Branch

theorem ω_ne (b : Branch s η₀ ω m q h w) : ω ≠ 0 := fun e => by simpa [e] using b.sq

theorem an_eta : AnalyticAt ℂ (fun x : ℂ × ℂ => etaK s η₀ x.1) (0, w) := by
  unfold etaK; exact analyticAt_const.add (analyticAt_fst.div_const)

/-- q along a holomorphic change of the argument. -/
theorem an (b : Branch s η₀ ω m q h w) {g : ℂ × ℂ → ℂ} (hg : AnalyticAt ℂ g (0, w)) :
    AnalyticAt ℂ (fun x : ℂ × ℂ => q x.1 (g x)) (0, w) :=
  AnalyticAt.comp₂ (h := fun x : ℂ × ℂ => q x.1 x.2) (f := fun x : ℂ × ℂ => x.1) (g := g) (b.holq _) analyticAt_fst hg

/-- The zeros of q_0 are isolated. -/
theorem isolated (b : Branch s η₀ ω m q h w) (v c : ℂ) : ∀ᶠ u in 𝓝[≠] v, q 0 (u + c) ≠ 0 := by
  have a0 : ∀ v, AnalyticAt ℂ (q 0) v := fun v =>
    AnalyticAt.comp₂ (h := fun x : ℂ × ℂ => q x.1 x.2) (f := fun _ => (0:ℂ)) (g := fun v => v) (b.holq v) analyticAt_const
      analyticAt_id
  have z0 : ∀ v, ∀ᶠ u in 𝓝[≠] v, q 0 u ≠ 0 := fun v => (a0 v).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun h1 =>
    b.q_ne ((AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (fun v _ => a0 v) isPreconnected_univ (mem_univ v) h1)
      (mem_univ w))
  have h1 : Tendsto (fun u => u + c) (𝓝[≠] v) (𝓝[≠] (v + c)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((by fun_prop : Continuous fun u : ℂ => u + c).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with u hu h2; exact hu (add_right_cancel h2))
  exact h1.eventually (z0 _)

/-- The product of the factors q_l, 0 ≤ l ≤ s+1, is holomorphic near (0,w) and does not vanish identically. -/
theorem generic (b : Branch s η₀ ω m q h w) : ∃ G : ℂ × ℂ → ℂ, AnalyticAt ℂ G (0, w) ∧ (∃ᶠ x in 𝓝 ((0:ℂ), w), G x ≠ 0) ∧
    ∀ x, G x ≠ 0 → ∀ l < s+2, q x.1 (x.2 + 2*l*etaK s η₀ x.1) ≠ 0 := by
  refine ⟨fun x => ∏ l ∈ Finset.range (s+2), q x.1 (x.2 + 2*l*etaK s η₀ x.1),
    Finset.analyticAt_fun_prod _ fun l _ => b.an (analyticAt_snd.add (analyticAt_const.mul an_eta)), ?_, fun x hx l hl =>
      Finset.prod_ne_zero_iff.1 hx l (Finset.mem_range.2 hl)⟩
  have h1 : ∀ᶠ v in 𝓝[≠] w, ∏ l ∈ Finset.range (s+2), q 0 (v + 2*l*etaK s η₀ 0) ≠ 0 := by
    filter_upwards [(Finset.eventually_all (Finset.range (s+2))).2 fun l _ => b.isolated w (2*l*η₀)] with v hv
    refine Finset.prod_ne_zero_iff.2 fun l hl => ?_
    rw [etaK_zero]; exact hv l hl
  have h2 : Tendsto (fun v : ℂ => ((0:ℂ), v)) (𝓝[≠] w) (𝓝 (0, w)) :=
    ((by fun_prop : Continuous fun v : ℂ => ((0:ℂ), v)).tendsto w).mono_left nhdsWithin_le_nhds
  exact h2.frequently (p := fun x : ℂ × ℂ => ∏ l ∈ Finset.range (s+2), q x.1 (x.2 + 2*l*etaK s η₀ x.1) ≠ 0) h1.frequently

theorem per_nhds (b : Branch s η₀ ω m q h w) : ∀ᶠ x in 𝓝 ((0:ℂ), w), ∀ v, q x.1 (v + 2*s*η₀) = ω * q x.1 v :=
  (continuous_fst.tendsto ((0:ℂ), w)).eventually b.per

/-- The factors q_s and q_{s+1} in terms of the arguments v+κ and v+κ+2η. -/
theorem last_ne (b : Branch s η₀ ω m q h w) {x : ℂ × ℂ} (hp : ∀ v, q x.1 (v + 2*s*η₀) = ω * q x.1 v)
    (hx : ∀ l < s+2, q x.1 (x.2 + 2*l*etaK s η₀ x.1) ≠ 0) :
    q x.1 (x.2 + x.1) ≠ 0 ∧ q x.1 (x.2 + x.1 + 2*etaK s η₀ x.1) ≠ 0 := by
  constructor
  · intro h7
    refine hx s (by omega) ?_
    rw [etaK_mul b.one_le, show x.2 + (2*s*η₀ + x.1) = x.2 + x.1 + 2*s*η₀ by ring, hp, h7, mul_zero]
  · intro h7
    refine hx (s+1) (by omega) ?_
    rw [show x.2 + 2*((s+1:ℕ):ℂ)*etaK s η₀ x.1 = x.2 + x.1 + 2*etaK s η₀ x.1 + 2*s*η₀ by
      push_cast; linear_combination etaK_mul (η₀ := η₀) b.one_le x.1, hp, h7, mul_zero]

theorem ct {F : ℂ × ℂ → ℂ} (h1 : AnalyticAt ℂ F (0, w)) : ∀ᶠ x in 𝓝 ((0:ℂ), w), ContinuousAt F x :=
  h1.eventually_analyticAt.mono fun _ h2 => h2.continuousAt

/-- The two identities of the proof of Lemma 5.4 near (0,w), for the holomorphic functions F_ij (11_resonance.tex:54-61). -/
theorem ids (b : Branch s η₀ ω m q h w) {A C D : ℂ → ℂ → ℂ} (hA : IsF s η₀ q h w 0 s A) (hC : IsF s η₀ q h w 1 s C)
    (hD : IsF s η₀ q h w 0 (s+1) D) :
    ∀ᶠ x : ℂ × ℂ in 𝓝 (0, w),
      A x.1 x.2 * q x.1 (x.2 + 2*etaK s η₀ x.1) = ω * h 0 x.1 x.2 * q x.1 (x.2+x.1) + C x.1 x.2 * q x.1 x.2 ∧
      D x.1 x.2 * q x.1 (x.2+x.1) =
        ω * h s x.1 x.2 * q x.1 x.2 + A x.1 x.2 * q x.1 (x.2 + x.1 + 2*etaK s η₀ x.1) := by
  obtain ⟨G, aG, G0, fG⟩ := b.generic
  have aqp := b.an (g := fun x => x.2 + x.1) (analyticAt_snd.add analyticAt_fst)
  have aq1 := b.an (g := fun x => x.2 + 2*etaK s η₀ x.1) (analyticAt_snd.add (analyticAt_const.mul an_eta))
  have aq1p := b.an (g := fun x => x.2 + x.1 + 2*etaK s η₀ x.1)
    ((analyticAt_snd.add analyticAt_fst).add (analyticAt_const.mul an_eta))
  have aq0 := b.an (g := fun x => x.2) analyticAt_snd
  have ah : ∀ l ≤ s, AnalyticAt ℂ (fun x : ℂ × ℂ => ω * h l x.1 x.2) (0, w) := fun l hl => analyticAt_const.mul (b.holh l hl)
  refine Eventually.and ?_ ?_
  · refine agree aG G0 (ct (hA.1.mul aq1)) (ct (((ah 0 (Nat.zero_le s)).mul aqp).add (hC.1.mul aq0))) ?_
    filter_upwards [hA.2, hC.2, b.per_nhds] with x h1 h2 h3 h4
    rw [h1 fun l hl => fG x h4 l (by have := (Finset.mem_Icc.1 hl).2; omega),
      h2 fun l hl => fG x h4 l (by have := (Finset.mem_Icc.1 hl).2; omega)]
    have h5 := fG x h4 0 (by omega)
    have h6 := fG x h4 1 (by omega)
    push_cast at h5 h6
    exact sum_A b.one_le h3 (by simpa using h5) (by simpa using h6)
  · refine agree aG G0 (ct (hD.1.mul aqp)) (ct (((ah s le_rfl).mul aq0).add (hA.1.mul aq1p))) ?_
    filter_upwards [hA.2, hD.2, b.per_nhds] with x h1 h2 h3 h4
    rw [h1 fun l hl => fG x h4 l (by have := (Finset.mem_Icc.1 hl).2; omega),
      h2 fun l hl => fG x h4 l (by have := (Finset.mem_Icc.1 hl).2; omega)]
    obtain ⟨h5, h6⟩ := b.last_ne h3 (fG x h4)
    exact sum_D b.one_le b.sq h3 h5 h6

/-- The identity for B_* near (0,w). -/
theorem ids_B (b : Branch s η₀ ω m q h w) {B C : ℂ → ℂ → ℂ} (hB : IsF s η₀ q h w 1 (s+1) B) (hC : IsF s η₀ q h w 1 s C) :
    ∀ᶠ x : ℂ × ℂ in 𝓝 (0, w), B x.1 x.2 * q x.1 (x.2+x.1) =
      ω * h s x.1 x.2 * q x.1 (x.2 + 2*etaK s η₀ x.1) + C x.1 x.2 * q x.1 (x.2 + x.1 + 2*etaK s η₀ x.1) := by
  obtain ⟨G, aG, G0, fG⟩ := b.generic
  have aqp := b.an (g := fun x => x.2 + x.1) (analyticAt_snd.add analyticAt_fst)
  have aq1 := b.an (g := fun x => x.2 + 2*etaK s η₀ x.1) (analyticAt_snd.add (analyticAt_const.mul an_eta))
  have aq1p := b.an (g := fun x => x.2 + x.1 + 2*etaK s η₀ x.1)
    ((analyticAt_snd.add analyticAt_fst).add (analyticAt_const.mul an_eta))
  refine agree aG G0 (ct (hB.1.mul aqp)) (ct (((analyticAt_const.mul (b.holh s le_rfl)).mul aq1).add (hC.1.mul aq1p))) ?_
  filter_upwards [hB.2, hC.2, b.per_nhds] with x h1 h2 h3 h4
  rw [h1 fun l hl => fG x h4 l (by have := (Finset.mem_Icc.1 hl).2; omega),
    h2 fun l hl => fG x h4 l (by have := (Finset.mem_Icc.1 hl).2; omega)]
  obtain ⟨h5, h6⟩ := b.last_ne h3 (fG x h4)
  exact sum_B b.one_le b.sq h3 h5 h6

/-- (3.11) for the holomorphic functions at κ = 0: A B_* = (ω_* h + C)(ω_* h_s + C). -/
theorem cycle (b : Branch s η₀ ω m q h w) {A B C D : ℂ → ℂ → ℂ} (hA : IsF s η₀ q h w 0 s A) (hB : IsF s η₀ q h w 1 (s+1) B)
    (hC : IsF s η₀ q h w 1 s C) (hD : IsF s η₀ q h w 0 (s+1) D) :
    A 0 w * B 0 w = (ω * h 0 0 w + C 0 w) * (ω * h s 0 w + C 0 w) := by
  have t : Tendsto (fun v : ℂ => ((0:ℂ), v)) (𝓝 w) (𝓝 (0, w)) := (by fun_prop : Continuous fun v : ℂ => ((0:ℂ), v)).tendsto w
  have cv : ∀ {F : ℂ → ℂ → ℂ}, AnalyticAt ℂ (fun x : ℂ × ℂ => F x.1 x.2) (0, w) → ContinuousAt (F 0) w := fun hF =>
    ContinuousAt.comp (f := fun v : ℂ => ((0:ℂ), v)) hF.continuousAt t
  have h1 : ∀ᶠ v in 𝓝[≠] w, A 0 v * B 0 v = (ω * h 0 0 v + C 0 v) * (ω * h s 0 v + C 0 v) := by
    filter_upwards [nhdsWithin_le_nhds (t.eventually (b.ids hA hC hD)), nhdsWithin_le_nhds (t.eventually (b.ids_B hB hC)),
      b.isolated w 0, b.isolated w (2*η₀)] with v e1 e2 e3 e4
    have e5 := e1.1
    simp only [etaK_zero, add_zero] at e2 e3 e5
    apply mul_right_cancel₀ (mul_ne_zero e3 e4)
    linear_combination (B 0 v * q 0 v) * e5 + (ω * h 0 0 v + C 0 v) * q 0 v * e2
  have c1 : ContinuousAt (fun v => A 0 v * B 0 v) w := (cv hA.1).mul (cv hB.1)
  have c2 : ContinuousAt (fun v => (ω * h 0 0 v + C 0 v) * (ω * h s 0 v + C 0 v)) w :=
    (((cv (b.holh 0 (Nat.zero_le s))).const_mul ω).add (cv hC.1)).mul (((cv (b.holh s le_rfl)).const_mul ω).add (cv hC.1))
  exact tendsto_nhds_unique (c1.tendsto.mono_left nhdsWithin_le_nhds)
    ((c2.tendsto.mono_left nhdsWithin_le_nhds).congr' (h1.mono fun v e => e.symm))

/-- (3.11): p_s = (1 + ω_* C/h)(1 + ω_* C/h_s) at κ = 0. -/
theorem pS_eq (b : Branch s η₀ ω m q h w) (hm : m ≠ 0) {A B C D : ℂ → ℂ → ℂ} (hA : IsF s η₀ q h w 0 s A)
    (hB : IsF s η₀ q h w 1 (s+1) B) (hC : IsF s η₀ q h w 1 s C) (hD : IsF s η₀ q h w 0 (s+1) D) :
    pS s h A B w = (1 + ω * (C 0 w / h 0 0 w)) * (1 + ω * (C 0 w / h s 0 w)) := by
  have h1 := b.h_ne
  have h2 : h s 0 w ≠ 0 := by rw [b.h_s]; exact mul_ne_zero hm h1
  unfold pS
  rw [b.cycle hA hB hC hD, smul_eq_mul]
  field_simp
  linear_combination (h 0 0 w * h s 0 w - C 0 w ^ 2) * b.sq

end Branch

/-- At a point where no factor q_l vanishes the sums themselves are the functions F_ij. -/
theorem isF_FK (b : Branch s η₀ ω m q h w) {i j : ℕ} (hj : j ≤ s+1) (h0 : ∀ l ∈ Finset.Icc i j, q 0 (w + 2*l*η₀) ≠ 0) :
    IsF s η₀ q h w i j (FK s η₀ q h i j) := by
  refine ⟨?_, Eventually.of_forall fun x _ => rfl⟩
  have aq : ∀ l : ℕ, AnalyticAt ℂ (fun x : ℂ × ℂ => q x.1 (x.2 + 2*l*etaK s η₀ x.1)) (0, w) := fun l =>
    b.an (analyticAt_snd.add (analyticAt_const.mul Branch.an_eta))
  unfold FK Fu Yr
  refine ((aq i).mul (aq j)).mul (Finset.analyticAt_fun_sum _ fun l hl => ?_)
  obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hl
  refine (b.holh l (by omega)).div ((aq l).mul (aq (l+1))) (mul_ne_zero ?_ ?_)
  · simp only [etaK_zero]; exact h0 l (Finset.mem_Icc.2 ⟨h1, h2.le⟩)
  · simp only [etaK_zero]; exact h0 (l+1) (Finset.mem_Icc.2 ⟨by omega, h2⟩)

/-! ### The square root -/

theorem rootH_zero {h₀ : ℂ → ℂ → ℂ} (h0 : h₀ 0 w ≠ 0) : rootH h₀ w 0 = h₀ 0 w := by
  unfold rootH
  rw [sub_zero, ← sq, div_self (pow_ne_zero 2 h0), Complex.one_cpow, mul_one]

/-- `rootH` is a square root of h_κ(w) h_κ(w-κ). -/
theorem rootH_sq {h₀ : ℂ → ℂ → ℂ} (h0 : h₀ 0 w ≠ 0) (κ : ℂ) : rootH h₀ w κ ^ 2 = h₀ κ w * h₀ κ (w-κ) := by
  unfold rootH
  rw [mul_pow, Complex.cpow_nat_inv_pow _ two_ne_zero]
  field_simp

theorem rootH_deriv {h₀ : ℂ → ℂ → ℂ} (hf : DifferentiableAt ℂ (fun x : ℂ × ℂ => h₀ x.1 x.2) (0, w)) (h0 : h₀ 0 w ≠ 0) :
    HasDerivAt (rootH h₀ w) (deriv (fun κ => h₀ κ w) 0 - deriv (h₀ 0) w / 2) 0 := by
  have h1 := curve hf (hasDerivAt_const (0:ℂ) w) rfl
  have h2 := curve hf ((hasDerivAt_id (0:ℂ)).const_sub w) (sub_zero w)
  have h3 := ((h1.mul h2).div_const ((h₀ 0 w)^2)).cpow_const (c := ((2:ℕ)⁻¹ : ℂ)) (by
    simp only [Pi.mul_apply, id, sub_zero]
    rw [← sq, div_self (pow_ne_zero 2 h0)]; exact Complex.one_mem_slitPlane)
  have h4 := h3.const_mul (h₀ 0 w)
  refine h4.congr_deriv ?_
  simp only [Pi.mul_apply, id, sub_zero, smul_eq_mul]
  rw [← sq, div_self (pow_ne_zero 2 h0), Complex.one_cpow]
  push_cast
  field_simp
  ring

/-- M_κ is differentiable at κ = 0. -/
theorem MK_diff {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] {h₀ : ℂ → ℂ → ℂ} {C D : ℂ → ℂ → 𝔸} (hω0 : ω ≠ 0)
    (hf : DifferentiableAt ℂ (fun x : ℂ × ℂ => h₀ x.1 x.2) (0, w)) (h0 : h₀ 0 w ≠ 0)
    (hC : DifferentiableAt ℂ (fun x : ℂ × ℂ => C x.1 x.2) (0, w)) (hD : DifferentiableAt ℂ (fun x : ℂ × ℂ => D x.1 x.2) (0, w)) :
    DifferentiableAt ℂ (MK ω h₀ C D w) 0 := by
  have cm : HasDerivAt (fun κ : ℂ => w - κ) (-1) 0 := (hasDerivAt_id (0:ℂ)).const_sub w
  unfold MK
  refine DifferentiableAt.fun_smul (((rootH_deriv hf h0).differentiableAt.const_mul ω).fun_inv ?_)
    ((curve hD cm (sub_zero w)).differentiableAt.fun_sub (curve hC cm (sub_zero w)).differentiableAt)
  rw [rootH_zero h0]; exact mul_ne_zero hω0 h0

/-! ### Lemma 5.4 -/

/-- M_0 = 1 + m (the first statement of Lemma 5.4, on an eigenvector). -/
theorem M_zero (b : Branch s η₀ ω m q h w) {A C D : ℂ → ℂ → ℂ} (hA : IsF s η₀ q h w 0 s A) (hC : IsF s η₀ q h w 1 s C)
    (hD : IsF s η₀ q h w 0 (s+1) D) : MK ω (h 0) C D w 0 = 1 + m := by
  obtain ⟨h1, h2⟩ := (b.ids hA hC hD).self_of_nhds
  simp only [add_zero] at h1 h2
  have hω0 : ω ≠ 0 := fun e => by simpa [e] using b.sq
  have h3 := b.h_ne
  have h4 := b.q_ne
  rw [h1, b.h_s] at h2
  have h5 : D 0 w - C 0 w = ω * (1 + m) * h 0 0 w := by
    apply mul_right_cancel₀ h4
    linear_combination h2
  unfold MK
  rw [rootH_zero h3, sub_zero, h5, smul_eq_mul]
  field_simp

/-- **Lemma 5.4, eq. (5.16).**  N_* = (1-m) p_s P with P = q_0'/q_0, at every point where q_0 and h do not vanish; A may vanish
there, and the factors q_l with l ≠ 0 may vanish too. -/
theorem N_star (b : Branch s η₀ ω m q h w) {A C D : ℂ → ℂ → ℂ} (hA : IsF s η₀ q h w 0 s A) (hC : IsF s η₀ q h w 1 s C)
    (hD : IsF s η₀ q h w 0 (s+1) D) (B : ℂ → ℂ → ℂ) :
    Nst s ω m h A B C D w = (1-m) * pS s h A B w * logDeriv (q 0) w := by
  have M0 := M_zero b hA hC hD
  have hω0 : ω ≠ 0 := fun e => by simpa [e] using b.sq
  have h3 := b.h_ne
  have h4 := b.q_ne
  have dA := hA.1.differentiableAt
  have dC := hC.1.differentiableAt
  have dD := hD.1.differentiableAt
  have dq := (b.holq w).differentiableAt
  have dh := (b.holh 0 (Nat.zero_le s)).differentiableAt
  have dhs := (b.holh s le_rfl).differentiableAt
  have c0 : HasDerivAt (fun _ : ℂ => w) 0 0 := hasDerivAt_const _ _
  have cm : HasDerivAt (fun κ : ℂ => w - κ) (-1) 0 := (hasDerivAt_id (0:ℂ)).const_sub w
  have cp : HasDerivAt (fun κ : ℂ => w + κ) 1 0 := (hasDerivAt_id (0:ℂ)).const_add w
  have A0 := curve dA c0 rfl
  have A1 := curve dA cm (sub_zero w)
  have C0 := curve dC c0 rfl
  have C1 := curve dC cm (sub_zero w)
  have D1 := curve dD cm (sub_zero w)
  have q0 := curve dq c0 rfl
  have qm := curve dq cm (sub_zero w)
  have qp := curve dq cp (add_zero w)
  have H0 := curve dh c0 rfl
  have S1 := curve dhs cm (sub_zero w)
  have R0 := rootH_deriv dh h3
  have rz := rootH_zero (h₀ := h 0) h3
  -- M_κ is differentiable at 0
  have dM : HasDerivAt (MK ω (h 0) C D w) (deriv (MK ω (h 0) C D w) 0) 0 := (MK_diff hω0 dh h3 dC dD).hasDerivAt
  -- the coefficient of κ in h_{s,κ}(w-κ)
  have lam : deriv (fun κ => h s κ (w-κ)) 0 = h 0 0 w * lamE s h w + m * deriv (fun κ => h 0 κ w) 0 := by
    have h5 := S1.fun_div H0 h3
    unfold lamE
    rw [h5.deriv, S1.deriv]
    simp only [sub_zero, zero_smul, add_zero, b.h_s]
    field_simp
    ring
  -- the second identity times A, with the first one inserted
  have key : (fun κ => A κ w * (ω * rootH (h 0) w κ * MK ω (h 0) C D w κ + C κ (w-κ)) * q κ w) =ᶠ[𝓝 0] fun κ =>
      ω * h s κ (w-κ) * q κ (w-κ) * A κ w + A κ (w-κ) * (ω * h 0 κ w * q κ (w+κ) + C κ w * q κ w) := by
    have t0 : Tendsto (fun κ : ℂ => (κ, w)) (𝓝 0) (𝓝 (0, w)) := (by fun_prop : Continuous fun κ : ℂ => (κ, w)).tendsto 0
    have t1 : Tendsto (fun κ : ℂ => (κ, w-κ)) (𝓝 0) (𝓝 (0, w)) := by
      have := (by fun_prop : Continuous fun κ : ℂ => (κ, w-κ)).tendsto 0
      simpa using this
    have r0 : ∀ᶠ κ in 𝓝 (0:ℂ), rootH (h 0) w κ ≠ 0 := R0.continuousAt.eventually_ne (by rw [rz]; exact h3)
    filter_upwards [t0.eventually (b.ids hA hC hD), t1.eventually (b.ids hA hC hD), r0] with κ i1 i2 i3
    have e1 := i1.1
    have e2 := i2.2
    simp only [sub_add_cancel] at e1 e2
    have e3 : ω * rootH (h 0) w κ * MK ω (h 0) C D w κ = D κ (w-κ) - C κ (w-κ) := by
      unfold MK
      rw [smul_eq_mul]; field_simp
    rw [e3]
    linear_combination A κ w * e2 + A κ (w-κ) * e1
  have L1 := (A0.fun_mul (((R0.const_mul ω).fun_mul dM).fun_add C1)).fun_mul q0
  have R1 := (((S1.const_mul ω).fun_mul qm).fun_mul A0).fun_add
    (A1.fun_mul (((H0.const_mul ω).fun_mul qp).fun_add (C0.fun_mul q0)))
  have E := (L1.congr_of_eventuallyEq key.symm).unique R1
  rw [M0, rz] at E
  have S2 := S1.deriv
  simp only [sub_zero, add_zero, zero_smul, one_smul, neg_smul, b.h_s] at E S2
  rw [← S2, lam] at E
  have E' : A 0 w * q 0 w * (ω * h 0 0 w * deriv (MK ω (h 0) C D w) 0 - ω * (1+m) * deriv (h 0 0) w / 2 -
      ω * h 0 0 w * lamE s h w - deriv (C 0) w) =
      ω * h 0 0 w * (1-m) * deriv (q 0) w * A 0 w - deriv (A 0) w * (ω * h 0 0 w + C 0 w) * q 0 w := by
    linear_combination E
  have core : A 0 w * (deriv (MK ω (h 0) C D w) 0 - ((1+m) * (deriv (h 0 0) w / h 0 0 w) / 2 + lamE s h w) -
      ω / h 0 0 w * deriv (C 0) w) + deriv (A 0) w * (1 + ω / h 0 0 w * C 0 w) = (1-m) * A 0 w * (deriv (q 0) w / q 0 w) := by
    have h5 : ω * h 0 0 w * q 0 w ≠ 0 := mul_ne_zero (mul_ne_zero hω0 h3) h4
    refine mul_left_cancel₀ h5 ?_
    have h6 : h 0 0 w * (h 0 0 w)⁻¹ = 1 := mul_inv_cancel₀ h3
    have h7 : q 0 w * (q 0 w)⁻¹ = 1 := mul_inv_cancel₀ h4
    simp only [div_eq_mul_inv]
    linear_combination E' + (A 0 w * q 0 w * (-(ω * (1+m) * deriv (h 0 0) w / 2) - ω^2 * deriv (C 0) w) +
      ω^2 * q 0 w * deriv (A 0) w * C 0 w) * h6 - (ω * h 0 0 w * (1-m) * A 0 w * deriv (q 0) w) * h7 +
      (q 0 w * deriv (A 0) w * C 0 w - A 0 w * q 0 w * deriv (C 0) w) * b.sq
  unfold Nst pS uS
  simp only [smul_eq_mul, mul_one, logDeriv_apply]
  linear_combination ((h 0 0 w * h s 0 w)⁻¹ * B 0 w) * core

/-- (5.16) for the sums (eq:finite) at a point where no factor q_l vanishes. -/
theorem N_star_sum (b : Branch s η₀ ω m q h w) (h0 : ∀ l ≤ s+1, q 0 (w + 2*l*η₀) ≠ 0) :
    Nst s ω m h (FK s η₀ q h 0 s) (FK s η₀ q h 1 (s+1)) (FK s η₀ q h 1 s) (FK s η₀ q h 0 (s+1)) w =
      (1-m) * pS s h (FK s η₀ q h 0 s) (FK s η₀ q h 1 (s+1)) w * logDeriv (q 0) w :=
  N_star b (isF_FK b (by omega) fun l hl => h0 l (by have := (Finset.mem_Icc.1 hl).2; omega))
    (isF_FK b (by omega) fun l hl => h0 l (by have := (Finset.mem_Icc.1 hl).2; omega))
    (isF_FK b le_rfl fun l hl => h0 l (Finset.mem_Icc.1 hl).2) _

/-! ### The operators -/

section Operator
variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- a_κ(v) is the eigenvalue of A_κ(v) on the vector ψ_κ, for (κ,v) near (0,w). -/
def Eig (w : ℂ) (A : ℂ → ℂ → V →L[ℂ] V) (a : ℂ → ℂ → ℂ) (ψ : ℂ → V) : Prop :=
  ∀ᶠ x : ℂ × ℂ in 𝓝 (0, w), A x.1 x.2 (ψ x.1) = a x.1 x.2 • ψ x.1

/-- The operators A = F_{0s}, B_* = F_{1,s+1}, C = F_{1s}, D = F_{0,s+1} are holomorphic in (κ,v) near (0,w).  They have
common eigenvectors ψ_i(κ), differentiable at κ = 0, and the vectors ψ_i(0) span the space.  The eigenvalues on ψ_i(κ) are
the functions F_jk of the Baxter polynomial q_i. -/
structure Family (s : ℕ) (η₀ ω m : ℂ) (h : ℕ → ℂ → ℂ → ℂ) (w : ℂ) (A B C D : ℂ → ℂ → V →L[ℂ] V) (ψ : ι → ℂ → V)
    (q a b c d : ι → ℂ → ℂ → ℂ) : Prop where
  hA : DifferentiableAt ℂ (fun x : ℂ × ℂ => A x.1 x.2) (0, w)
  hC : DifferentiableAt ℂ (fun x : ℂ × ℂ => C x.1 x.2) (0, w)
  hD : DifferentiableAt ℂ (fun x : ℂ × ℂ => D x.1 x.2) (0, w)
  hψ : ∀ i, DifferentiableAt ℂ (ψ i) 0
  span : Submodule.span ℂ (range fun i => ψ i 0) = ⊤
  br : ∀ i, Branch s η₀ ω m (q i) h w
  fa : ∀ i, IsF s η₀ (q i) h w 0 s (a i)
  fb : ∀ i, IsF s η₀ (q i) h w 1 (s+1) (b i)
  fc : ∀ i, IsF s η₀ (q i) h w 1 s (c i)
  fd : ∀ i, IsF s η₀ (q i) h w 0 (s+1) (d i)
  ea : ∀ i, Eig w A (a i) (ψ i)
  eb : ∀ i, Eig w B (b i) (ψ i)
  ec : ∀ i, Eig w C (c i) (ψ i)
  ed : ∀ i, Eig w D (d i) (ψ i)

variable {A B C D : ℂ → ℂ → V →L[ℂ] V} {ψ : ι → ℂ → V} {q a b c d : ι → ℂ → ℂ → ℂ}

theorem Family.ext (F : Family s η₀ ω m h w A B C D ψ q a b c d) {X Y : V →L[ℂ] V} (h1 : ∀ i, X (ψ i 0) = Y (ψ i 0)) :
    X = Y :=
  ContinuousLinearMap.coe_injective (LinearMap.ext_on_range F.span h1)

theorem Family.MK_apply (F : Family s η₀ ω m h w A B C D ψ q a b c d) (i : ι) :
    ∀ᶠ κ in 𝓝 (0:ℂ), MK ω (h 0) C D w κ (ψ i κ) = MK ω (h 0) (c i) (d i) w κ • ψ i κ := by
  have t1 : Tendsto (fun κ : ℂ => (κ, w-κ)) (𝓝 0) (𝓝 (0, w)) := by
    have := (by fun_prop : Continuous fun κ : ℂ => (κ, w-κ)).tendsto 0
    simpa using this
  filter_upwards [t1.eventually (F.ec i), t1.eventually (F.ed i)] with κ h1 h2
  unfold MK
  rw [smul_apply, sub_apply, h1, h2, ← sub_smul, smul_smul, smul_eq_mul]

/-- **Lemma 5.4, first statement.**  M_0 = (1+m) I. -/
theorem Family.M_zero (F : Family s η₀ ω m h w A B C D ψ q a b c d) :
    MK ω (h 0) C D w 0 = (1+m) • (1 : V →L[ℂ] V) := F.ext fun i => by
  rw [(F.MK_apply i).self_of_nhds, Res.M_zero (F.br i) (F.fa i) (F.fc i) (F.fd i)]
  simp

/-- The derivatives of the eigenvectors cancel: the eigenvalue of M_1' on ψ_i(0) is the coefficient of κ in the eigenvalue of
M_κ (11_resonance.tex:63-65). -/
theorem Family.M_one (F : Family s η₀ ω m h w A B C D ψ q a b c d) (i : ι) :
    deriv (MK ω (h 0) C D w) 0 (ψ i 0) = deriv (MK ω (h 0) (c i) (d i) w) 0 • ψ i 0 := by
  have b := F.br i
  have hω0 : ω ≠ 0 := fun e => by simpa [e] using b.sq
  have dh := (b.holh 0 (Nat.zero_le s)).differentiableAt
  have h1 := (MK_diff hω0 dh b.h_ne F.hC F.hD).hasDerivAt.clm_apply (F.hψ i).hasDerivAt
  have h2 := (MK_diff hω0 dh b.h_ne (F.fc i).1.differentiableAt (F.fd i).1.differentiableAt).hasDerivAt.smul (F.hψ i).hasDerivAt
  have h3 := h1.unique (h2.congr_of_eventuallyEq (F.MK_apply i))
  rw [F.M_zero, Res.M_zero b (F.fa i) (F.fc i) (F.fd i)] at h3
  simp only [smul_apply, one_apply_eq_self] at h3
  rw [add_comm] at h3
  exact add_left_cancel h3

theorem Eig.deriv {A : ℂ → ℂ → V →L[ℂ] V} {a : ℂ → ℂ → ℂ} {ψ : ℂ → V} (e : Eig w A a ψ)
    (hA : DifferentiableAt ℂ (fun x : ℂ × ℂ => A x.1 x.2) (0, w)) (ha : DifferentiableAt ℂ (fun x : ℂ × ℂ => a x.1 x.2) (0, w)) :
    deriv (A 0) w (ψ 0) = deriv (a 0) w • ψ 0 := by
  have t1 : Tendsto (fun v : ℂ => ((0:ℂ), v)) (𝓝 w) (𝓝 (0, w)) := (by fun_prop : Continuous fun v : ℂ => ((0:ℂ), v)).tendsto w
  have d1 : DifferentiableAt ℂ (A 0) w :=
    DifferentiableAt.comp (f := fun v : ℂ => ((0:ℂ), v)) (g := fun x : ℂ × ℂ => A x.1 x.2) w hA (by fun_prop)
  have d2 : DifferentiableAt ℂ (a 0) w :=
    DifferentiableAt.comp (f := fun v : ℂ => ((0:ℂ), v)) (g := fun x : ℂ × ℂ => a x.1 x.2) w ha (by fun_prop)
  have h1 := d1.hasDerivAt.clm_apply (hasDerivAt_const w (ψ 0))
  have h2 := d2.hasDerivAt.smul_const (ψ 0)
  have h3 := h1.unique (h2.congr_of_eventuallyEq (t1.eventually e))
  simpa using h3

/-- **Lemma 5.4, eq. (5.16).**  In the basis ψ_i(0) the operator N_* is diagonal with the eigenvalues (1-m) p_s P. -/
theorem Family.N_star (F : Family s η₀ ω m h w A B C D ψ q a b c d) (i : ι) :
    Nst s ω m h A B C D w (ψ i 0) = ((1-m) * pS s h (a i) (b i) w * logDeriv (q i 0) w) • ψ i 0 := by
  rw [← Res.N_star (F.br i) (F.fa i) (F.fc i) (F.fd i) (b i)]
  have e1 := (F.ea i).self_of_nhds
  have e2 := (F.eb i).self_of_nhds
  have e3 := (F.ec i).self_of_nhds
  have e4 := (F.ea i).deriv F.hA (F.fa i).1.differentiableAt
  have e5 := (F.ec i).deriv F.hC (F.fc i).1.differentiableAt
  have e6 := F.M_one i
  simp only at e1 e2 e3
  unfold Nst pS uS
  simp only [add_apply, sub_apply, mul_apply_eq_comp, smul_apply,
    one_apply_eq_self, e1, e2, e3, e4, e5, e6, map_add, map_sub, map_smul, smul_eq_mul]
  module

/-- **Lemma 5.4, last statement.**  N_* = 0 at resonance, m = 1. -/
theorem Family.N_star_zero (F : Family s η₀ ω 1 h w A B C D ψ q a b c d) : Nst s ω 1 h A B C D w = 0 := F.ext fun i => by
  rw [F.N_star i, sub_self, zero_mul, zero_mul, zero_smul, zero_apply]

end Operator

#print axioms M_zero
#print axioms N_star
#print axioms N_star_sum
#print axioms Branch.pS_eq
#print axioms Family.N_star
#print axioms Family.N_star_zero

end XXZ.AnnalsGibbs.TBA.Res
