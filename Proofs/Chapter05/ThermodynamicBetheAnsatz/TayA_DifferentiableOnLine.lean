import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
Derivatives at β = 0 of order at most one in each of the variables β_1, …, β_n, for the comparison of Taylor coefficients in b
(07_thermal.tex:88-109 and 128-133; the left sides of (3.19)).

For a function F of β = (β_1, …, β_n) with values in a normed space, `mixed n F` is ∂_{β_1} ⋯ ∂_{β_n} F at β = 0.  Everything is
done by splitting off the first variable: `at0 F` is F(0, ·) and `d1 F` is ∂_1 F(0, ·).  `Reg n F` is the regularity that this
requires, and `Null n F` says in addition that all derivatives ∂_S F(0), S ⊂ {1, …, n}, are zero.  In the algebra with β_i² = 0
of the paper, `Null n F` means F = 0.

The regular functions are closed under sums, bounded linear maps and products (`Reg.add`, `Reg.clm`, `Reg.bilin`, `Reg.mul`), and
the functions with `Null` form an ideal (`Null.add`, `Null.clm`, `Null.mul_left`, `Null.mul_right`).  The main lemma is
`Null.core`: if D = 𝒦(Q D) + S near 0 with S in the ideal, and v = 𝒦(Q(0) v) has only the solution v = 0, then D is in the ideal.
Further, `mixed n` of g(β_1 + ⋯ + β_n) is the n-th derivative of g (`mixed_sum`), a sum of functions of one variable whose
derivatives at 0 vanish is in the ideal (`Null.single`), and holomorphy at every point with a common bound gives regularity in the
uniform norm (`Reg.of_pointwise`, `Reg.of_family`).
-/

set_option linter.unusedSectionVars false

noncomputable section
open Set Filter Metric
open scoped Topology BoundedContinuousFunction

namespace XXZ.AnnalsGibbs.TBA.Taylor

section Defs
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {n : ℕ}

/-- F(0, β). -/
def at0 (F : (Fin (n+1) → 𝕜) → E) (β : Fin n → 𝕜) : E := F (Fin.cons 0 β)

/-- ∂F/∂β_1 at (0, β), where β_1 is the first of the n+1 variables. -/
def d1 (F : (Fin (n+1) → 𝕜) → E) (β : Fin n → 𝕜) : E := deriv (fun s : 𝕜 => F (Fin.cons s β)) 0

/-- The mixed derivative of F of order one in each of the n variables at β = 0; the derivative in the first variable is taken
first. -/
def mixed : (n : ℕ) → ((Fin n → 𝕜) → E) → E
  | 0, F => F 0
  | n+1, F => mixed n (d1 F)

/-- F is continuous at 0, differentiable in the first variable at (0, β) for β near 0, and F(0, ·) and ∂_1 F(0, ·) have the same
property in the remaining variables.  For n = 0 there is no condition. -/
def Reg : (n : ℕ) → ((Fin n → 𝕜) → E) → Prop
  | 0, _ => True
  | n+1, F => ContinuousAt F 0 ∧ (∀ᶠ β in 𝓝 (0 : Fin n → 𝕜), DifferentiableAt 𝕜 (fun s : 𝕜 => F (Fin.cons s β)) 0) ∧
      Reg n (at0 F) ∧ Reg n (d1 F)

/-- F is regular and all derivatives ∂_S F(0) with S ⊂ {1, …, n}, of order one in each variable of S, vanish. -/
def Null : (n : ℕ) → ((Fin n → 𝕜) → E) → Prop
  | 0, F => F 0 = 0
  | n+1, F => ContinuousAt F 0 ∧ (∀ᶠ β in 𝓝 (0 : Fin n → 𝕜), DifferentiableAt 𝕜 (fun s : 𝕜 => F (Fin.cons s β)) 0) ∧
      Null n (at0 F) ∧ Null n (d1 F)

theorem cons_cont : Continuous fun p : 𝕜 × (Fin n → 𝕜) => (Fin.cons p.1 p.2 : Fin (n+1) → 𝕜) :=
  Continuous.finCons (A := fun _ => 𝕜) continuous_fst continuous_snd

theorem cons_zero' : (Fin.cons 0 0 : Fin (n+1) → 𝕜) = 0 := by
  funext i; refine Fin.cases rfl (fun _ => rfl) i

theorem cons_left (β : Fin n → 𝕜) : Continuous fun s : 𝕜 => (Fin.cons s β : Fin (n+1) → 𝕜) :=
  cons_cont.comp (continuous_id.prodMk continuous_const)

theorem cons_right (s : 𝕜) : Continuous fun β : Fin n → 𝕜 => (Fin.cons s β : Fin (n+1) → 𝕜) :=
  cons_cont.comp (continuous_const.prodMk continuous_id)

theorem tendsto_cons : Tendsto (fun β : Fin n → 𝕜 => (Fin.cons 0 β : Fin (n+1) → 𝕜)) (𝓝 0) (𝓝 0) :=
  (cons_right 0).tendsto' 0 0 cons_zero'

/-- What holds near 0 in n+1 variables holds, for β near 0, for all s near 0 at (s, β). -/
theorem near {P : (Fin (n+1) → 𝕜) → Prop} (h : ∀ᶠ β in 𝓝 0, P β) :
    ∀ᶠ β in 𝓝 (0 : Fin n → 𝕜), ∀ᶠ s in 𝓝 (0:𝕜), P (Fin.cons s β) := by
  filter_upwards [tendsto_cons.eventually h.eventually_nhds] with β hβ
  exact (cons_left β).continuousAt.eventually hβ

variable {F G : (Fin (n+1) → 𝕜) → E}

theorem at0_congr (h : F =ᶠ[𝓝 0] G) : at0 F =ᶠ[𝓝 0] at0 G := (near h).mono fun _ hβ => hβ.self_of_nhds

theorem d1_congr (h : F =ᶠ[𝓝 0] G) : d1 F =ᶠ[𝓝 0] d1 G := (near h).mono fun _ hβ => EventuallyEq.deriv_eq hβ

theorem at0_zero (F : (Fin (n+1) → 𝕜) → E) : at0 F 0 = F 0 := congrArg F cons_zero'

theorem at0_cont (h : ContinuousAt F 0) : ContinuousAt (at0 F) 0 := by
  have h1 : ContinuousAt F (Fin.cons 0 (0 : Fin n → 𝕜)) := by rwa [cons_zero']
  exact h1.comp (f := fun β : Fin n → 𝕜 => (Fin.cons 0 β : Fin (n+1) → 𝕜)) (cons_right 0).continuousAt

end Defs

section Closure
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂] {E₃ : Type*} [NormedAddCommGroup E₃] [NormedSpace 𝕜 E₃]

theorem Reg.rest {n : ℕ} {F : (Fin (n+1) → 𝕜) → E} (h : Reg (n+1) F) : Reg n (at0 F) := h.2.2.1
theorem Reg.der {n : ℕ} {F : (Fin (n+1) → 𝕜) → E} (h : Reg (n+1) F) : Reg n (d1 F) := h.2.2.2
theorem Reg.diff {n : ℕ} {F : (Fin (n+1) → 𝕜) → E} (h : Reg (n+1) F) :
    ∀ᶠ β in 𝓝 (0 : Fin n → 𝕜), DifferentiableAt 𝕜 (fun s : 𝕜 => F (Fin.cons s β)) 0 := h.2.1
theorem Null.rest {n : ℕ} {F : (Fin (n+1) → 𝕜) → E} (h : Null (n+1) F) : Null n (at0 F) := h.2.2.1
theorem Null.der {n : ℕ} {F : (Fin (n+1) → 𝕜) → E} (h : Null (n+1) F) : Null n (d1 F) := h.2.2.2

theorem Reg.continuousAt : ∀ {n : ℕ} {F : (Fin n → 𝕜) → E}, Reg n F → ContinuousAt F 0
  | 0, _, _ => continuous_of_discreteTopology.continuousAt
  | _+1, _, h => h.1

theorem Null.reg : ∀ {n : ℕ} {F : (Fin n → 𝕜) → E}, Null n F → Reg n F
  | 0, _, _ => trivial
  | _+1, _, h => ⟨h.1, h.2.1, h.rest.reg, h.der.reg⟩

/-- A function in the ideal vanishes at 0. -/
theorem Null.zero : ∀ {n : ℕ} {F : (Fin n → 𝕜) → E}, Null n F → F 0 = 0
  | 0, _, h => h
  | _+1, F, h => by rw [← at0_zero F]; exact h.rest.zero

/-- The mixed derivative of a function in the ideal is zero. -/
theorem Null.mixed : ∀ {n : ℕ} {F : (Fin n → 𝕜) → E}, Null n F → mixed n F = 0
  | 0, _, h => h
  | _+1, _, h => h.der.mixed

theorem Reg.congr : ∀ {n : ℕ} {F G : (Fin n → 𝕜) → E}, Reg n F → F =ᶠ[𝓝 0] G → Reg n G
  | 0, _, _, _, _ => trivial
  | _+1, _, _, h, e => ⟨h.1.congr e, by
      filter_upwards [h.2.1, near e] with β h1 h2 using h1.congr_of_eventuallyEq (EventuallyEq.symm h2),
      h.rest.congr (at0_congr e), h.der.congr (d1_congr e)⟩

theorem Null.congr : ∀ {n : ℕ} {F G : (Fin n → 𝕜) → E}, Null n F → F =ᶠ[𝓝 0] G → Null n G
  | 0, _, _, h, e => e.self_of_nhds.symm.trans h
  | _+1, _, _, h, e => ⟨h.1.congr e, by
      filter_upwards [h.2.1, near e] with β h1 h2 using h1.congr_of_eventuallyEq (EventuallyEq.symm h2),
      h.rest.congr (at0_congr e), h.der.congr (d1_congr e)⟩

theorem mixed_congr : ∀ {n : ℕ} {F G : (Fin n → 𝕜) → E}, F =ᶠ[𝓝 0] G → mixed n F = mixed n G
  | 0, _, _, e => e.self_of_nhds
  | n+1, F, G, e => by change mixed n (d1 F) = mixed n (d1 G); exact mixed_congr (d1_congr e)

theorem d1_const {n : ℕ} (c : E) : d1 (n := n) (fun _ : Fin (n+1) → 𝕜 => c) = fun _ => 0 := by
  funext β; exact deriv_const 0 c

theorem Reg.const : ∀ {n : ℕ} (c : E), Reg n fun _ : Fin n → 𝕜 => c
  | 0, _ => trivial
  | _+1, c => ⟨continuousAt_const, Eventually.of_forall fun _ => differentiableAt_const c, Reg.const c, by
      rw [d1_const]; exact Reg.const 0⟩

theorem Null.zero_fun : ∀ {n : ℕ}, Null n fun _ : Fin n → 𝕜 => (0:E)
  | 0 => rfl
  | _+1 => ⟨continuousAt_const, Eventually.of_forall fun _ => differentiableAt_const 0, Null.zero_fun, by
      rw [d1_const]; exact Null.zero_fun⟩

/-! ### Bounded linear maps, sums and products -/

section Rules
variable {n : ℕ} {F : (Fin (n+1) → 𝕜) → E} {G : (Fin (n+1) → 𝕜) → E₂}

theorem d1_bilin (B : E →L[𝕜] E₂ →L[𝕜] E₃)
    (hF : ∀ᶠ β in 𝓝 (0 : Fin n → 𝕜), DifferentiableAt 𝕜 (fun s : 𝕜 => F (Fin.cons s β)) 0)
    (hG : ∀ᶠ β in 𝓝 (0 : Fin n → 𝕜), DifferentiableAt 𝕜 (fun s : 𝕜 => G (Fin.cons s β)) 0) :
    (∀ᶠ β in 𝓝 (0 : Fin n → 𝕜), DifferentiableAt 𝕜 (fun s : 𝕜 => B (F (Fin.cons s β)) (G (Fin.cons s β))) 0) ∧
    (fun β => B (at0 F β) (d1 G β) + B (d1 F β) (at0 G β)) =ᶠ[𝓝 0] d1 fun β => B (F β) (G β) := by
  have h := fun β (h1 : DifferentiableAt 𝕜 (fun s : 𝕜 => F (Fin.cons s β)) 0)
    (h2 : DifferentiableAt 𝕜 (fun s : 𝕜 => G (Fin.cons s β)) 0) =>
      B.hasFDerivAt_of_bilinear h1.hasDerivAt.hasFDerivAt h2.hasDerivAt.hasFDerivAt
  constructor
  · filter_upwards [hF, hG] with β h1 h2 using (h β h1 h2).differentiableAt
  · filter_upwards [hF, hG] with β h1 h2
    have h3 := (h β h1 h2).hasDerivAt.deriv
    simp only [d1, at0]
    rw [h3]
    simp

theorem d1_add {F' : (Fin (n+1) → 𝕜) → E}
    (hF : ∀ᶠ β in 𝓝 (0 : Fin n → 𝕜), DifferentiableAt 𝕜 (fun s : 𝕜 => F (Fin.cons s β)) 0)
    (hG : ∀ᶠ β in 𝓝 (0 : Fin n → 𝕜), DifferentiableAt 𝕜 (fun s : 𝕜 => F' (Fin.cons s β)) 0) :
    (fun β => d1 F β + d1 F' β) =ᶠ[𝓝 0] d1 fun β => F β + F' β := by
  filter_upwards [hF, hG] with β h1 h2 using (deriv_add h1 h2).symm

theorem d1_clm (A : E →L[𝕜] E₂) (hF : ∀ᶠ β in 𝓝 (0 : Fin n → 𝕜), DifferentiableAt 𝕜 (fun s : 𝕜 => F (Fin.cons s β)) 0) :
    (fun β => A (d1 F β)) =ᶠ[𝓝 0] d1 fun β => A (F β) := by
  filter_upwards [hF] with β h1 using (A.hasFDerivAt.comp_hasDerivAt (0:𝕜) h1.hasDerivAt).deriv.symm

end Rules

/-- Bounded linear maps preserve regularity. -/
theorem Reg.clm (A : E →L[𝕜] E₂) : ∀ {n : ℕ} {F : (Fin n → 𝕜) → E}, Reg n F → Reg n fun β => A (F β)
  | 0, _, _ => trivial
  | _+1, _, h => ⟨A.continuous.continuousAt.comp h.1, by
      filter_upwards [h.2.1] with β h1 using A.differentiableAt.comp (0:𝕜) h1, h.rest.clm A, (h.der.clm A).congr (d1_clm A h.2.1)⟩

/-- Bounded linear maps preserve the ideal. -/
theorem Null.clm (A : E →L[𝕜] E₂) : ∀ {n : ℕ} {F : (Fin n → 𝕜) → E}, Null n F → Null n fun β => A (F β)
  | 0, _, h => by change A _ = 0; rw [show _ = (0:E) from h, map_zero]
  | _+1, _, h => ⟨A.continuous.continuousAt.comp h.1, by
      filter_upwards [h.2.1] with β h1 using A.differentiableAt.comp (0:𝕜) h1, h.rest.clm A, (h.der.clm A).congr (d1_clm A h.2.1)⟩

theorem Reg.add : ∀ {n : ℕ} {F G : (Fin n → 𝕜) → E}, Reg n F → Reg n G → Reg n fun β => F β + G β
  | 0, _, _, _, _ => trivial
  | _+1, _, _, h, h' => ⟨h.1.add h'.1, by filter_upwards [h.2.1, h'.2.1] with β h1 h2 using h1.add h2, h.rest.add h'.rest,
      (h.der.add h'.der).congr (d1_add h.2.1 h'.2.1)⟩

theorem Null.add : ∀ {n : ℕ} {F G : (Fin n → 𝕜) → E}, Null n F → Null n G → Null n fun β => F β + G β
  | 0, _, _, h, h' => by change _ + _ = (0:E); rw [show _ = (0:E) from h, show _ = (0:E) from h', add_zero]
  | _+1, _, _, h, h' => ⟨h.1.add h'.1, by filter_upwards [h.2.1, h'.2.1] with β h1 h2 using h1.add h2, h.rest.add h'.rest,
      (h.der.add h'.der).congr (d1_add h.2.1 h'.2.1)⟩

theorem Reg.neg {n : ℕ} {F : (Fin n → 𝕜) → E} (h : Reg n F) : Reg n fun β => -F β := h.clm (-ContinuousLinearMap.id 𝕜 E)
theorem Null.neg {n : ℕ} {F : (Fin n → 𝕜) → E} (h : Null n F) : Null n fun β => -F β := h.clm (-ContinuousLinearMap.id 𝕜 E)

theorem Reg.sub {n : ℕ} {F G : (Fin n → 𝕜) → E} (h : Reg n F) (h' : Reg n G) : Reg n fun β => F β - G β :=
  (h.add h'.neg).congr (Eventually.of_forall fun _ => (sub_eq_add_neg _ _).symm)
theorem Null.sub {n : ℕ} {F G : (Fin n → 𝕜) → E} (h : Null n F) (h' : Null n G) : Null n fun β => F β - G β :=
  (h.add h'.neg).congr (Eventually.of_forall fun _ => (sub_eq_add_neg _ _).symm)

theorem Reg.sum {ι : Type*} (s : Finset ι) {n : ℕ} {F : ι → (Fin n → 𝕜) → E} (h : ∀ i ∈ s, Reg n (F i)) :
    Reg n fun β => ∑ i ∈ s, F i β := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Reg.const (0:E)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Null.sum {ι : Type*} (s : Finset ι) {n : ℕ} {F : ι → (Fin n → 𝕜) → E} (h : ∀ i ∈ s, Null n (F i)) :
    Null n fun β => ∑ i ∈ s, F i β := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Null.zero_fun (𝕜 := 𝕜) (E := E)
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Products for a bounded bilinear map are regular. -/
theorem Reg.bilin (B : E →L[𝕜] E₂ →L[𝕜] E₃) : ∀ {n : ℕ} {F : (Fin n → 𝕜) → E} {G : (Fin n → 𝕜) → E₂}, Reg n F → Reg n G →
    Reg n fun β => B (F β) (G β)
  | 0, _, _, _, _ => trivial
  | _+1, _, _, h, h' => ⟨(B.continuous.continuousAt.comp h.1).clm_apply h'.1, (d1_bilin B h.2.1 h'.2.1).1, h.rest.bilin B h'.rest,
      ((h.rest.bilin B h'.der).add (h.der.bilin B h'.rest)).congr (d1_bilin B h.2.1 h'.2.1).2⟩

/-- The ideal property for a bounded bilinear map, first factor. -/
theorem Null.bilin_left (B : E →L[𝕜] E₂ →L[𝕜] E₃) : ∀ {n : ℕ} {F : (Fin n → 𝕜) → E} {G : (Fin n → 𝕜) → E₂}, Null n F → Reg n G →
    Null n fun β => B (F β) (G β)
  | 0, _, _, h, _ => by change B _ _ = 0; rw [show _ = (0:E) from h, map_zero]; rfl
  | _+1, _, _, h, h' => ⟨(B.continuous.continuousAt.comp h.1).clm_apply h'.1, (d1_bilin B h.2.1 h'.2.1).1,
      h.rest.bilin_left B h'.rest,
      ((h.rest.bilin_left B h'.der).add (h.der.bilin_left B h'.rest)).congr (d1_bilin B h.2.1 h'.2.1).2⟩

/-- The ideal property for a bounded bilinear map, second factor. -/
theorem Null.bilin_right (B : E →L[𝕜] E₂ →L[𝕜] E₃) {n : ℕ} {F : (Fin n → 𝕜) → E} {G : (Fin n → 𝕜) → E₂} (h : Reg n F)
    (h' : Null n G) : Null n fun β => B (F β) (G β) := h'.bilin_left B.flip h

theorem Reg.smul {n : ℕ} {f : (Fin n → 𝕜) → 𝕜} {F : (Fin n → 𝕜) → E} (h : Reg n f) (h' : Reg n F) : Reg n fun β => f β • F β :=
  h.bilin (ContinuousLinearMap.lsmul 𝕜 𝕜) h'

theorem Null.smul_right {n : ℕ} {f : (Fin n → 𝕜) → 𝕜} {F : (Fin n → 𝕜) → E} (h : Null n f) (h' : Reg n F) :
    Null n fun β => f β • F β := h.bilin_left (ContinuousLinearMap.lsmul 𝕜 𝕜) h'

theorem Null.smul_left {n : ℕ} {f : (Fin n → 𝕜) → 𝕜} {F : (Fin n → 𝕜) → E} (h : Reg n f) (h' : Null n F) :
    Null n fun β => f β • F β := Null.bilin_right (ContinuousLinearMap.lsmul 𝕜 𝕜) h h'

section Algebra
variable {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A] {n : ℕ} {F G : (Fin n → 𝕜) → A}

theorem Reg.mul (h : Reg n F) (h' : Reg n G) : Reg n fun β => F β * G β := h.bilin (ContinuousLinearMap.mul 𝕜 A) h'

/-- The functions in the ideal are stable under multiplication by regular functions. -/
theorem Null.mul_right (h : Null n F) (h' : Reg n G) : Null n fun β => F β * G β := h.bilin_left (ContinuousLinearMap.mul 𝕜 A) h'

theorem Null.mul_left (h : Reg n F) (h' : Null n G) : Null n fun β => F β * G β :=
  Null.bilin_right (ContinuousLinearMap.mul 𝕜 A) h h'

end Algebra

/-! ### The mixed derivative -/

theorem mixed_add : ∀ {n : ℕ} {F G : (Fin n → 𝕜) → E}, Reg n F → Reg n G → mixed n (fun β => F β + G β) = mixed n F + mixed n G
  | 0, _, _, _, _ => rfl
  | _+1, _, _, h, h' => (mixed_congr (d1_add h.2.1 h'.2.1)).symm.trans (mixed_add h.der h'.der)

theorem mixed_clm (A : E →L[𝕜] E₂) : ∀ {n : ℕ} {F : (Fin n → 𝕜) → E}, Reg n F → mixed n (fun β => A (F β)) = A (mixed n F)
  | 0, _, _ => rfl
  | _+1, _, h => (mixed_congr (d1_clm A h.2.1)).symm.trans (mixed_clm A h.der)

/-- Two regular functions that differ by a function in the ideal have the same mixed derivative. -/
theorem mixed_eq {n : ℕ} {F G : (Fin n → 𝕜) → E} (h : Null n fun β => F β - G β) (hG : Reg n G) : mixed n F = mixed n G := by
  have h1 := mixed_add h.reg hG
  rw [h.mixed, zero_add] at h1
  rw [← h1]
  exact mixed_congr (Eventually.of_forall fun β => (sub_add_cancel _ _).symm)

/-- The mixed derivative of g(c + β_1 + ⋯ + β_n) at β = 0 is the n-th derivative of g at c. -/
theorem mixed_comp_sum : ∀ {n : ℕ} (g : 𝕜 → E) (c : 𝕜), mixed n (fun β : Fin n → 𝕜 => g (c + ∑ i, β i)) = iteratedDeriv n g c
  | 0, g, c => by change g _ = _; simp
  | n+1, g, c => by
    have e : d1 (fun β : Fin (n+1) → 𝕜 => g (c + ∑ i, β i)) = fun β : Fin n → 𝕜 => deriv g (c + ∑ i, β i) := by
      funext β
      unfold d1
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
      have h1 := deriv_comp_add_const (f := g) (a := c + ∑ i, β i) (x := 0)
      rw [zero_add] at h1
      rw [← h1]
      congr 1
      funext s
      congr 1
      ring
    change mixed n (d1 _) = _
    rw [e, mixed_comp_sum (deriv g) c, iteratedDeriv_succ']

/-- The mixed derivative of g(β_1 + ⋯ + β_n) at β = 0 is the n-th derivative of g at 0. -/
theorem mixed_sum {n : ℕ} (g : 𝕜 → E) : mixed n (fun β : Fin n → 𝕜 => g (∑ i, β i)) = iteratedDeriv n g 0 := by
  have h := mixed_comp_sum (n := n) g 0
  simpa only [zero_add] using h

/-! ### Sums of functions of one variable -/

section Single

theorem single_split {n : ℕ} (c : E) (e : Fin (n+1) → 𝕜 → E) (s : 𝕜) (β : Fin n → 𝕜) :
    c + ∑ i, e i ((Fin.cons s β : Fin (n+1) → 𝕜) i) = e 0 s + (c + ∑ i : Fin n, e i.succ (β i)) := by
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  abel

theorem single_cont {n : ℕ} (c : E) {e : Fin n → 𝕜 → E} (h : ∀ i, ContinuousAt (e i) 0) :
    ContinuousAt (fun β : Fin n → 𝕜 => c + ∑ i, e i (β i)) 0 :=
  continuousAt_const.add (tendsto_finsetSum _ fun i _ =>
    ((h i).tendsto.comp ((continuous_apply i).tendsto' (0 : Fin n → 𝕜) 0 rfl)))

/-- A sum of functions of one variable, each differentiable at 0, is regular. -/
theorem Reg.single : ∀ {n : ℕ} (c : E) {e : Fin n → 𝕜 → E}, (∀ i, DifferentiableAt 𝕜 (e i) 0) →
    Reg n fun β : Fin n → 𝕜 => c + ∑ i, e i (β i)
  | 0, _, _, _ => trivial
  | n+1, c, e, h => by
    refine ⟨single_cont c fun i => (h i).continuousAt, Eventually.of_forall fun β => ?_, ?_, ?_⟩
    · simp only [single_split]
      exact (h 0).add_const _
    · have h1 : at0 (fun β : Fin (n+1) → 𝕜 => c + ∑ i, e i (β i)) = fun β => (e 0 0 + c) + ∑ i : Fin n, e i.succ (β i) := by
        funext β; unfold at0; beta_reduce; rw [single_split, add_assoc]
      rw [h1]; exact Reg.single _ fun i => h i.succ
    · have h1 : d1 (fun β : Fin (n+1) → 𝕜 => c + ∑ i, e i (β i)) = fun _ => deriv (e 0) 0 := by
        funext β; unfold d1; simp only [single_split]; exact deriv_add_const _
      rw [h1]; exact Reg.const _

/-- A sum of functions of one variable is in the ideal if its value at 0 and the derivatives of the terms at 0 are zero. -/
theorem Null.single : ∀ {n : ℕ} {c : E} {e : Fin n → 𝕜 → E}, (∀ i, HasDerivAt (e i) 0 0) → c + ∑ i, e i 0 = 0 →
    Null n fun β : Fin n → 𝕜 => c + ∑ i, e i (β i)
  | 0, _, _, _, h0 => h0
  | n+1, c, e, h, h0 => by
    refine ⟨single_cont c fun i => (h i).continuousAt, Eventually.of_forall fun β => ?_, ?_, ?_⟩
    · simp only [single_split]
      exact (h 0).differentiableAt.add_const _
    · have h1 : at0 (fun β : Fin (n+1) → 𝕜 => c + ∑ i, e i (β i)) = fun β => (e 0 0 + c) + ∑ i : Fin n, e i.succ (β i) := by
        funext β; unfold at0; beta_reduce; rw [single_split, add_assoc]
      rw [h1]
      refine Null.single (fun i => h i.succ) ?_
      rw [Fin.sum_univ_succ] at h0
      rw [← h0]; abel
    · have h1 : d1 (fun β : Fin (n+1) → 𝕜 => c + ∑ i, e i (β i)) = fun _ => 0 := by
        funext β; unfold d1; simp only [single_split]; rw [deriv_add_const, (h 0).deriv]
      rw [h1]; exact Null.zero_fun

end Single

/-! ### The main lemma -/

/-- Let D = A(β) D + E near β = 0, where A(β) is a regular family of bounded operators, E is in the ideal, and v = A(0) v has only
the solution v = 0.  Then D is in the ideal. -/
theorem Null.core_op {T : E →L[𝕜] E} (hT : ∀ v, v = T v → v = 0) :
    ∀ {n : ℕ} {D S : (Fin n → 𝕜) → E} {A : (Fin n → 𝕜) → E →L[𝕜] E}, Reg n D → Reg n A → A 0 = T → Null n S →
      (D =ᶠ[𝓝 0] fun β => A β (D β) + S β) → Null n D
  | 0, D, S, A, _, _, hA, hS, h => by
    have h1 : D 0 = A 0 (D 0) + S 0 := h.self_of_nhds
    rw [show S 0 = 0 from hS, add_zero, hA] at h1
    exact hT _ h1
  | n+1, D, S, A, hD, hA, hA0, hS, h => by
    have h0 : Null n (at0 D) := Null.core_op hT hD.rest hA.rest ((at0_zero A).trans hA0) hS.rest (at0_congr h)
    refine ⟨hD.1, hD.2.1, h0, ?_⟩
    let B : (E →L[𝕜] E) →L[𝕜] E →L[𝕜] E := ContinuousLinearMap.id 𝕜 (E →L[𝕜] E)
    have h1 : Null n fun β => B (d1 A β) (at0 D β) + d1 S β := (Null.bilin_right B hA.der h0).add hS.der
    refine Null.core_op hT hD.der hA.rest ((at0_zero A).trans hA0) h1 ?_
    have h2 := d1_bilin B hA.2.1 hD.2.1
    have h3 := d1_add (F := fun β => B (A β) (D β)) (F' := S) h2.1 hS.2.1
    refine (d1_congr h).trans (h3.symm.trans ?_)
    filter_upwards [h2.2] with β h4
    rw [← h4]
    change at0 A β (d1 D β) + d1 A β (at0 D β) + d1 S β = _
    rw [add_assoc]
    rfl

/-- **The comparison of Taylor coefficients** (07_thermal.tex:93-97).  Let 𝒦 be a bounded operator on a Banach algebra and let
D = 𝒦(Q D) + S near β = 0, where Q is regular with Q(0) = q⁰ and S is in the ideal.  If v = 𝒦(q⁰ v) has only the solution v = 0,
then D is in the ideal, so all derivatives of D at β = 0 of order one in each variable vanish. -/
theorem Null.core {A : Type*} [NormedRing A] [NormedAlgebra 𝕜 A] (K : A →L[𝕜] A) {q : A} (hK : ∀ v, v = K (q * v) → v = 0)
    {n : ℕ} {D Q S : (Fin n → 𝕜) → A} (hD : Reg n D) (hQ : Reg n Q) (hq : Q 0 = q) (hS : Null n S)
    (h : D =ᶠ[𝓝 0] fun β => K (Q β * D β) + S β) : Null n D := by
  let L : A →L[𝕜] A →L[𝕜] A := (ContinuousLinearMap.compL 𝕜 A A A K).comp (ContinuousLinearMap.mul 𝕜 A)
  exact Null.core_op (T := L q) hK hD (hQ.clm L) (congrArg L hq) hS h

end Closure

/-! ### Sources of regular functions -/

section Smooth
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- A function with n continuous derivatives at 0 is regular. -/
theorem Reg.of_contDiffAt : ∀ {n : ℕ} {F : (Fin n → 𝕜) → E}, ContDiffAt 𝕜 n F 0 → Reg n F
  | 0, _, _ => trivial
  | n+1, F, h => by
    have hc : ContDiff 𝕜 (n+1 : ℕ) fun p : 𝕜 × (Fin n → 𝕜) => (Fin.cons p.1 p.2 : Fin (n+1) → 𝕜) := by
      refine contDiff_pi.2 fun i => ?_
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using contDiff_fst
      · simp only [Fin.cons_succ]
        exact (contDiff_apply 𝕜 (fun _ : Fin n => 𝕜) i).comp contDiff_snd
    have h1 : ContDiffAt 𝕜 (n+1 : ℕ) (fun p : 𝕜 × (Fin n → 𝕜) => F (Fin.cons p.1 p.2)) (0, 0) :=
      ContDiffAt.comp (0, 0) (by rw [cons_zero']; exact h) hc.contDiffAt
    have hi : ContDiffAt 𝕜 (n : ℕ) (fun β : Fin n → 𝕜 => ((0:𝕜), β)) 0 := contDiffAt_const.prodMk contDiffAt_id
    refine ⟨h.continuousAt, ?_, Reg.of_contDiffAt ?_, Reg.of_contDiffAt ?_⟩
    · have h2 : ∀ᶠ p in 𝓝 ((0:𝕜), (0 : Fin n → 𝕜)), DifferentiableAt 𝕜 (fun p : 𝕜 × (Fin n → 𝕜) => F (Fin.cons p.1 p.2)) p :=
        (h1.eventually (by simp)).mono fun p hp => hp.differentiableAt (by simp)
      have h3 : Tendsto (fun β : Fin n → 𝕜 => ((0:𝕜), β)) (𝓝 0) (𝓝 (0, 0)) := (Continuous.prodMk_right 0).tendsto 0
      filter_upwards [h3.eventually h2] with β hβ
      exact hβ.comp (0:𝕜) (f := fun s : 𝕜 => (s, β)) (differentiableAt_id.prodMk (differentiableAt_const β))
    · exact ContDiffAt.comp (0 : Fin n → 𝕜) (f := fun β : Fin n → 𝕜 => ((0:𝕜), β))
        (g := fun p : 𝕜 × (Fin n → 𝕜) => F (Fin.cons p.1 p.2)) (h1.of_le (by exact_mod_cast Nat.le_succ n)) hi
    · have h2 : ContDiffAt 𝕜 (n : ℕ)
          (fun β : Fin n → 𝕜 => fderiv 𝕜 (fun p : 𝕜 × (Fin n → 𝕜) => F (Fin.cons p.1 p.2)) (0, β) (1, 0)) 0 :=
        (ContDiffAt.comp (0 : Fin n → 𝕜) (h1.fderiv_right (by simp)) hi).clm_apply contDiffAt_const
      refine h2.congr_of_eventuallyEq ?_
      have h3 : ∀ᶠ p in 𝓝 ((0:𝕜), (0 : Fin n → 𝕜)), DifferentiableAt 𝕜 (fun p : 𝕜 × (Fin n → 𝕜) => F (Fin.cons p.1 p.2)) p :=
        (h1.eventually (by simp)).mono fun p hp => hp.differentiableAt (by simp)
      have h4 : Tendsto (fun β : Fin n → 𝕜 => ((0:𝕜), β)) (𝓝 0) (𝓝 (0, 0)) := (Continuous.prodMk_right 0).tendsto 0
      filter_upwards [h4.eventually h3] with β hβ
      have h5 : HasDerivAt (fun s : 𝕜 => (s, β)) (1, 0) (0:𝕜) := (hasDerivAt_id (0:𝕜)).prodMk (hasDerivAt_const (0:𝕜) β)
      exact (hβ.hasFDerivAt.comp_hasDerivAt (0:𝕜) h5).deriv

/-- g(c + β_1 + ⋯ + β_n) is regular if g has n continuous derivatives at c. -/
theorem Reg.comp_sum {n : ℕ} {g : 𝕜 → E} {c : 𝕜} (h : ContDiffAt 𝕜 n g c) : Reg n fun β : Fin n → 𝕜 => g (c + ∑ i, β i) := by
  refine Reg.of_contDiffAt (ContDiffAt.comp (0 : Fin n → 𝕜) (f := fun β : Fin n → 𝕜 => c + ∑ i, β i) (by simpa using h) ?_)
  exact contDiffAt_const.add (ContDiffAt.sum fun i _ => (contDiff_apply 𝕜 (fun _ : Fin n => 𝕜) i).contDiffAt)

end Smooth

/-! ### Holomorphic families -/

section Holo
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {α : Type*} [TopologicalSpace α]

/-- Taylor's formula of order two at the centre of a ball for a bounded holomorphic function on a normed space, with a constant
that depends only on the bound and on the radius. -/
theorem second_order {f : V → W} {c z : V} {r M : ℝ} (hd : DifferentiableOn ℂ f (ball c r)) (hM : ∀ z ∈ ball c r, ‖f z‖ ≤ M)
    (hz : z ∈ ball c r) : ‖f z - f c - fderiv ℂ f c (z - c)‖ ≤ 4 * M * (‖z - c‖ / r) ^ 2 := by
  have hr : 0 < r := pos_of_mem_ball hz
  have hc : c ∈ ball c r := mem_ball_self hr
  have h1 : MapsTo f (ball c r) (closedBall (f c) (2 * M)) := fun w hw => by
    rw [mem_closedBall, dist_eq_norm]; linarith [norm_sub_le (f w) (f c), hM w hw, hM c hc]
  have h2 := Complex.norm_fderiv_le_div_of_mapsTo_ball hd h1 hr
  have hg : DifferentiableOn ℂ (fun z => f z - fderiv ℂ f c (z - c)) (ball c r) :=
    hd.sub ((fderiv ℂ f c).differentiable.comp (differentiable_id.sub_const c)).differentiableOn
  have h3 : MapsTo (fun z => f z - fderiv ℂ f c (z - c)) (ball c r) (closedBall (f c - fderiv ℂ f c (c - c)) (4 * M)) := by
    intro w hw
    have h4 : ‖fderiv ℂ f c (w - c)‖ ≤ 2 * M := by
      refine ((fderiv ℂ f c).le_opNorm _).trans ((mul_le_mul h2 (mem_ball_iff_norm.1 hw).le (norm_nonneg _)
        ((norm_nonneg _).trans h2)).trans_eq (div_mul_cancel₀ _ hr.ne'))
    have h5 := h1 hw
    rw [mem_closedBall, dist_eq_norm] at h5 ⊢
    rw [sub_self, map_zero, sub_zero, sub_right_comm]
    linarith [norm_sub_le (f w - f c) (fderiv ℂ f c (w - c))]
  have h4 := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO (n := 1) hg h3 ?_ hz
  · rw [dist_eq_norm, dist_eq_norm, sub_self, map_zero, sub_zero, sub_right_comm] at h4
    exact h4
  · have h5 := (hd.differentiableAt (ball_mem_nhds c hr)).hasFDerivAt.isLittleO
    simp only [pow_one, sub_self, map_zero, sub_zero]
    refine (h5.norm_right).congr_left fun w => ?_
    exact (sub_right_comm _ _ _)

/-- A function on a ball with values in the bounded continuous functions is differentiable at the centre in the uniform norm if it
is bounded and holomorphic at every point of the parameter space. -/
theorem differentiableAt_sup {F : V → α →ᵇ W} {c : V} {r M : ℝ} (hr : 0 < r) (hM : ∀ z ∈ ball c r, ‖F z‖ ≤ M)
    (hF : ∀ a, DifferentiableOn ℂ (fun z => F z a) (ball c r)) : DifferentiableAt ℂ F c := by
  have hb : ∀ a, ∀ z ∈ ball c r, ‖F z a‖ ≤ M := fun a z hz => ((F z).norm_coe_le_norm a).trans (hM z hz)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM c (mem_ball_self hr))
  have h1 : ∀ a, ‖fderiv ℂ (fun z => F z a) c‖ ≤ 2 * M / r := fun a =>
    Complex.norm_fderiv_le_div_of_mapsTo_ball (hF a) (fun w hw => by
      rw [mem_closedBall, dist_eq_norm]
      linarith [norm_sub_le (F w a) (F c a), hb a w hw, hb a c (mem_ball_self hr)]) hr
  have h2 : ∀ a v, ‖v‖ < r → ‖F (c + v) a - F c a - fderiv ℂ (fun z => F z a) c v‖ ≤ 4 * M * (‖v‖ / r) ^ 2 := fun a v hv => by
    have h := second_order (hF a) (hb a) (z := c + v) (by rwa [mem_ball_iff_norm, add_sub_cancel_left])
    rwa [add_sub_cancel_left] at h
  have hc : ∀ v, Continuous fun a => fderiv ℂ (fun z => F z a) c v := fun v => by
    refine continuous_of_uniform_approx_of_continuous fun u hu => ?_
    obtain ⟨ε, hε, hu⟩ := Metric.mem_uniformity_dist.1 hu
    have e1 : ∀ᶠ t in 𝓝[>] (0:ℝ), t * ‖v‖ < r := by
      have h : Tendsto (fun t : ℝ => t * ‖v‖) (𝓝 0) (𝓝 0) := (continuous_mul_const ‖v‖).tendsto' 0 0 (zero_mul _)
      exact (h.eventually (gt_mem_nhds hr)).filter_mono nhdsWithin_le_nhds
    have e2 : ∀ᶠ t in 𝓝[>] (0:ℝ), t * (4 * M * (‖v‖ / r) ^ 2) < ε := by
      have h : Tendsto (fun t : ℝ => t * (4 * M * (‖v‖ / r) ^ 2)) (𝓝 0) (𝓝 0) :=
        (continuous_mul_const _).tendsto' 0 0 (zero_mul _)
      exact (h.eventually (gt_mem_nhds hε)).filter_mono nhdsWithin_le_nhds
    obtain ⟨t, h3, h4, h5⟩ := (e1.and (e2.and self_mem_nhdsWithin)).exists
    have ht : 0 < t := h5
    have htn : ‖(t:ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht.le]
    have ht0 : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
    refine ⟨fun a => (t:ℂ)⁻¹ • (F (c + (t:ℂ) • v) a - F c a), ((F _).continuous.sub (F _).continuous).const_smul _,
      fun a => hu ?_⟩
    have h6 := h2 a ((t:ℂ) • v) (by rwa [norm_smul, htn])
    rw [map_smul, norm_smul, htn] at h6
    rw [dist_comm, dist_eq_norm]
    have h7 : (t:ℂ)⁻¹ • (F (c + (t:ℂ) • v) a - F c a) - fderiv ℂ (fun z => F z a) c v =
        (t:ℂ)⁻¹ • (F (c + (t:ℂ) • v) a - F c a - (t:ℂ) • fderiv ℂ (fun z => F z a) c v) := by
      rw [smul_sub _ (F (c + (t:ℂ) • v) a - F c a), smul_smul, inv_mul_cancel₀ ht0, one_smul]
    rw [h7, norm_smul, norm_inv, htn]
    calc t⁻¹ * _ ≤ t⁻¹ * (4 * M * (t * ‖v‖ / r) ^ 2) := by gcongr
      _ = t * (4 * M * (‖v‖ / r) ^ 2) := by field_simp
      _ < ε := h4
  have hbd : ∀ v a, ‖fderiv ℂ (fun z => F z a) c v‖ ≤ 2 * M / r * ‖v‖ := fun v a =>
    ((fderiv ℂ (fun z => F z a) c).le_opNorm v).trans (mul_le_mul_of_nonneg_right (h1 a) (norm_nonneg v))
  let L₀ : V →ₗ[ℂ] α →ᵇ W :=
    { toFun := fun v => BoundedContinuousFunction.ofNormedAddCommGroup (fun a => fderiv ℂ (fun z => F z a) c v) (hc v) _ (hbd v)
      map_add' := fun v w => by ext a; exact map_add (fderiv ℂ (fun z => F z a) c) v w
      map_smul' := fun k v => by ext a; exact map_smul (fderiv ℂ (fun z => F z a) c) k v }
  have hL₀ : ∀ v, ‖L₀ v‖ ≤ 2 * M / r * ‖v‖ := fun v =>
    BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by positivity) (hbd v)
  let L : V →L[ℂ] α →ᵇ W := L₀.mkContinuous _ hL₀
  refine HasFDerivAt.differentiableAt (f' := L) (hasFDerivAt_iff_isLittleO_nhds_zero.2 ?_)
  refine (Asymptotics.IsBigO.of_bound (4 * M / r ^ 2) (g := fun h : V => ‖h‖ ^ 2) ?_).trans_isLittleO
    (Asymptotics.isLittleO_norm_pow_id one_lt_two)
  filter_upwards [ball_mem_nhds (0:V) hr] with v hv
  rw [Real.norm_of_nonneg (by positivity)]
  refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun a => ?_
  have h := h2 a v (mem_ball_zero_iff.1 hv)
  calc _ ≤ 4 * M * (‖v‖ / r) ^ 2 := h
    _ = 4 * M / r ^ 2 * ‖v‖ ^ 2 := by ring

/-- The function a ↦ f a as a bounded continuous function, and 0 if f is not bounded or not continuous. -/
def toB (f : α → W) : α →ᵇ W :=
  open Classical in
  if h : Continuous f ∧ ∃ C, ∀ a, ‖f a‖ ≤ C then
    BoundedContinuousFunction.ofNormedAddCommGroup f h.1 h.2.choose h.2.choose_spec else 0

theorem toB_apply {f : α → W} (h : Continuous f) {C : ℝ} (hC : ∀ a, ‖f a‖ ≤ C) (a : α) : toB f a = f a := by
  unfold toB
  rw [dite_eq_left ⟨h, C, hC⟩]
  rfl

theorem norm_toB_le {f : α → W} {C : ℝ} (h0 : 0 ≤ C) (hC : ∀ a, ‖f a‖ ≤ C) : ‖toB f‖ ≤ C := by
  unfold toB
  split_ifs with h
  · exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ h0 hC
  · rwa [norm_zero]

/-- The same for a family of functions z ↦ (a ↦ f z a), each continuous and bounded by M for z in a ball. -/
theorem differentiableAt_toB {f : V → α → W} {c : V} {r M : ℝ} (hr : 0 < r) (hc : ∀ z ∈ ball c r, Continuous (f z))
    (hM : ∀ z ∈ ball c r, ∀ a, ‖f z a‖ ≤ M) (hd : ∀ a, DifferentiableOn ℂ (fun z => f z a) (ball c r)) :
    DifferentiableAt ℂ (fun z => toB (f z)) c := by
  refine differentiableAt_sup (M := max M 0) hr (fun z hz => norm_toB_le (le_max_right _ _) fun a => (hM z hz a).trans
    (le_max_left _ _)) fun a => (hd a).congr fun z hz => toB_apply (hc z hz) (hM z hz) a

/-- The derivative at 0 as a bounded functional of the values on a circle (Cauchy's formula). -/
theorem cauchy_functional [CompleteSpace W] {ρ : ℝ} (hρ : 0 < ρ) : ∃ A : (ℝ →ᵇ W) →L[ℂ] W, ∀ (g : ℂ → W) (φ : ℝ →ᵇ W),
    DifferentiableOn ℂ g (closedBall 0 ρ) → (∀ θ, φ θ = g (circleMap 0 ρ θ)) → deriv g 0 = A φ := by
  have hne : ∀ θ, circleMap 0 ρ θ ≠ 0 := fun θ => circleMap_ne_center hρ.ne'
  obtain ⟨k, hk0⟩ : ∃ k : ℝ → ℂ, k = fun θ => (circleMap 0 ρ θ)⁻¹ * Complex.I := ⟨_, rfl⟩
  have hk : Continuous k := by
    rw [hk0]; exact ((continuous_circleMap 0 ρ).inv₀ hne).mul continuous_const
  have hkn : ∀ θ, ‖k θ‖ ≤ 1 / ρ := fun θ => by
    have h : ‖circleMap 0 ρ θ‖ = ρ := by simp [abs_of_pos hρ]
    rw [hk0]
    beta_reduce
    rw [norm_mul, norm_inv, h, Complex.norm_I, mul_one, one_div]
  have hint : ∀ φ : ℝ →ᵇ W, IntervalIntegrable (fun θ => k θ • φ θ) MeasureTheory.volume 0 (2 * Real.pi) := fun φ =>
    (hk.smul φ.continuous).intervalIntegrable _ _
  let L : (ℝ →ᵇ W) →ₗ[ℂ] W :=
    { toFun := fun φ => ∫ θ in (0:ℝ)..2 * Real.pi, k θ • φ θ
      map_add' := fun φ ψ => by
        have h := intervalIntegral.integral_add (hint φ) (hint ψ)
        refine Eq.trans ?_ h
        exact intervalIntegral.integral_congr fun θ _ => smul_add (k θ) (φ θ) (ψ θ)
      map_smul' := fun c φ => by
        have h := intervalIntegral.integral_smul (μ := MeasureTheory.volume) (a := 0) (b := 2 * Real.pi) c fun θ => k θ • φ θ
        rw [RingHom.id_apply]
        refine Eq.trans ?_ h
        exact intervalIntegral.integral_congr fun θ _ => smul_comm (k θ) c (φ θ) }
  have hL : ∀ φ, ‖L φ‖ ≤ 1 / ρ * (2 * Real.pi) * ‖φ‖ := fun φ => by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1 / ρ * ‖φ‖) fun θ _ => ?_).trans_eq ?_
    · rw [norm_smul]
      exact mul_le_mul (hkn θ) (φ.norm_coe_le_norm θ) (norm_nonneg _) (by positivity)
    · rw [sub_zero, abs_of_pos Real.two_pi_pos]; ring
  refine ⟨(2 * Real.pi * Complex.I : ℂ)⁻¹ • L.mkContinuous _ hL, fun g φ hg hφ => ?_⟩
  have h5 := hg.deriv_eq_smul_circleIntegral hρ
  change _ = (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∫ θ in (0:ℝ)..2 * Real.pi, k θ • φ θ
  rw [eq_inv_smul_iff₀ Complex.two_pi_I_ne_zero, ← h5]
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have h6 : deriv (circleMap 0 ρ) θ * (1 / (circleMap 0 ρ θ - 0) ^ 2) = k θ := by
    rw [deriv_circleMap, sub_zero, hk0]
    have := hne θ
    field_simp
  beta_reduce
  rw [hφ, ← h6, mul_smul]

/-- The derivative of a holomorphic function on an open set of a normed space in a fixed direction is holomorphic. -/
theorem differentiableOn_line [CompleteSpace W] {f : V → W} {U : Set V} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (v : V) :
    DifferentiableOn ℂ (fun z => deriv (fun s : ℂ => f (z + s • v)) 0) U := by
  intro z₀ hz₀
  obtain ⟨r, hr, h1⟩ : ∃ r > 0, ∀ z ∈ ball z₀ r, z ∈ U ∧ ‖f z‖ < ‖f z₀‖ + 1 := Metric.eventually_nhds_iff_ball.1
    ((hU.eventually_mem hz₀).and ((hf.continuousOn.continuousAt (hU.mem_nhds hz₀)).norm.eventually (gt_mem_nhds (lt_add_one _))))
  set ρ := r / (2 * (‖v‖ + 1)) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hin : ∀ z ∈ ball z₀ (r/2), ∀ s : ℂ, ‖s‖ ≤ ρ → z + s • v ∈ ball z₀ r := fun z hz s hs => by
    rw [mem_ball_iff_norm] at hz ⊢
    have h2 : ‖s • v‖ ≤ r / 2 := by
      rw [norm_smul]
      calc ‖s‖ * ‖v‖ ≤ ρ * (‖v‖ + 1) := by gcongr; linarith
        _ = r / 2 := by rw [hρ]; field_simp
    calc ‖z + s • v - z₀‖ = ‖(z - z₀) + s • v‖ := by congr 1; abel
      _ ≤ ‖z - z₀‖ + ‖s • v‖ := norm_add_le _ _
      _ < r := by linarith
  have hcm : ∀ θ, ‖circleMap 0 ρ θ‖ ≤ ρ := fun θ => by simp [abs_of_pos hρ0]
  have hline : ∀ z ∈ ball z₀ (r/2), ∀ s : ℂ, ‖s‖ ≤ ρ → DifferentiableAt ℂ f (z + s • v) := fun z hz s hs =>
    hf.differentiableAt (hU.mem_nhds (h1 _ (hin z hz s hs)).1)
  have h2 : DifferentiableAt ℂ (fun z => toB fun θ : ℝ => f (z + circleMap 0 ρ θ • v)) z₀ := by
    refine differentiableAt_toB (M := ‖f z₀‖ + 1) (half_pos hr) (fun z hz => ?_) (fun z hz θ => (h1 _ (hin z hz _ (hcm θ))).2.le)
      fun θ z hz => ?_
    · refine continuous_iff_continuousAt.2 fun θ => ?_
      exact ContinuousAt.comp (g := f) (f := fun θ : ℝ => z + circleMap 0 ρ θ • v) (hline z hz _ (hcm θ)).continuousAt
        ((continuous_const.add ((continuous_circleMap 0 ρ).smul continuous_const)).continuousAt)
    · exact (DifferentiableAt.comp (g := f) (f := fun z : V => z + circleMap 0 ρ θ • v) z (hline z hz _ (hcm θ))
        (differentiableAt_id.add_const _)).differentiableWithinAt
  obtain ⟨A, hA⟩ := cauchy_functional (W := W) hρ0
  have h3 : ∀ z ∈ ball z₀ (r/2), deriv (fun s : ℂ => f (z + s • v)) 0 =
      A (toB fun θ : ℝ => f (z + circleMap 0 ρ θ • v)) := by
    intro z hz
    have h4 : DifferentiableOn ℂ (fun s : ℂ => f (z + s • v)) (closedBall 0 ρ) := fun s hs =>
      (DifferentiableAt.comp (g := f) (f := fun s : ℂ => z + s • v) s (hline z hz s (mem_closedBall_zero_iff.1 hs))
        ((differentiableAt_id.smul_const v).const_add z)).differentiableWithinAt
    have h6 : Continuous fun θ : ℝ => f (z + circleMap 0 ρ θ • v) := continuous_iff_continuousAt.2 fun θ =>
      ContinuousAt.comp (g := f) (f := fun θ : ℝ => z + circleMap 0 ρ θ • v) (hline z hz _ (hcm θ)).continuousAt
        ((continuous_const.add ((continuous_circleMap 0 ρ).smul continuous_const)).continuousAt)
    exact hA _ _ h4 fun θ => toB_apply h6 (fun θ => (h1 _ (hin z hz _ (hcm θ))).2.le) θ
  refine DifferentiableAt.differentiableWithinAt ?_
  refine DifferentiableAt.congr_of_eventuallyEq ?_ (Filter.eventually_of_mem (ball_mem_nhds z₀ (half_pos hr)) h3)
  exact A.differentiableAt.comp z₀ h2

/-- A function that is complex differentiable near 0, with values in a Banach space, is regular. -/
theorem Reg.of_differentiable [CompleteSpace W] : ∀ {n : ℕ} {F : (Fin n → ℂ) → W}, (∀ᶠ β in 𝓝 0, DifferentiableAt ℂ F β) → Reg n F
  | 0, _, _ => trivial
  | n+1, F, h => by
    have hl : ∀ (β : Fin n → ℂ) s, (Fin.cons s β : Fin (n+1) → ℂ) = Fin.cons 0 β + s • Fin.cons 1 0 := fun β s => by
      funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp
    have hc : Differentiable ℂ fun β : Fin n → ℂ => (Fin.cons 0 β : Fin (n+1) → ℂ) := by
      refine differentiable_pi.2 fun i => ?_
      refine Fin.cases ?_ (fun i => ?_) i
      · simp only [Fin.cons_zero]; exact differentiable_const _
      · simp only [Fin.cons_succ]; exact differentiable_apply i
    refine ⟨h.self_of_nhds.continuousAt, ?_, Reg.of_differentiable ?_, Reg.of_differentiable ?_⟩
    · filter_upwards [near h] with β hβ
      have h1 : DifferentiableAt ℂ (fun s : ℂ => (Fin.cons s β : Fin (n+1) → ℂ)) 0 := by
        rw [show (fun s : ℂ => (Fin.cons s β : Fin (n+1) → ℂ)) = fun s => Fin.cons 0 β + s • Fin.cons 1 0 from funext (hl β)]
        exact (differentiableAt_id.smul_const _).const_add _
      exact DifferentiableAt.comp (g := F) (f := fun s : ℂ => (Fin.cons s β : Fin (n+1) → ℂ)) (0:ℂ) hβ.self_of_nhds h1
    · filter_upwards [near h] with β hβ
      exact DifferentiableAt.comp (g := F) (f := fun β : Fin n → ℂ => (Fin.cons 0 β : Fin (n+1) → ℂ)) β hβ.self_of_nhds
        hc.differentiableAt
    · obtain ⟨U, hU, hUo, h0⟩ := _root_.eventually_nhds_iff.1 h
      have h1 := differentiableOn_line hUo (fun β hβ => (hU β hβ).differentiableWithinAt) (Fin.cons 1 0 : Fin (n+1) → ℂ)
      filter_upwards [tendsto_cons.eventually (hUo.mem_nhds h0)] with β hβ
      have h2 : d1 F = fun β : Fin n → ℂ => deriv (fun s : ℂ => F (Fin.cons 0 β + s • Fin.cons 1 0)) 0 := by
        funext β; unfold d1; simp only [← hl]
      rw [h2]
      exact DifferentiableAt.comp (g := fun z : Fin (n+1) → ℂ => deriv (fun s : ℂ => F (z + s • Fin.cons 1 0)) 0)
        (f := fun β : Fin n → ℂ => (Fin.cons 0 β : Fin (n+1) → ℂ)) β (h1.differentiableAt (hUo.mem_nhds hβ)) hc.differentiableAt

/-- **Criterion for regularity.**  A function of β with values in the bounded continuous functions is regular if it is bounded
near 0 in the uniform norm and holomorphic near 0 at every point of the parameter space. -/
theorem Reg.of_pointwise [CompleteSpace W] {n : ℕ} {F : (Fin n → ℂ) → α →ᵇ W} {r M : ℝ} (hr : 0 < r)
    (hM : ∀ β ∈ ball 0 r, ‖F β‖ ≤ M) (hF : ∀ a, DifferentiableOn ℂ (fun β => F β a) (ball 0 r)) : Reg n F := by
  refine Reg.of_differentiable ?_
  filter_upwards [ball_mem_nhds 0 (half_pos hr)] with β hβ
  have h1 : ball β (r/2) ⊆ ball 0 r := fun z hz => by
    rw [mem_ball] at *; linarith [dist_triangle z β 0]
  exact differentiableAt_sup (half_pos hr) (fun z hz => hM z (h1 hz)) fun a => (hF a).mono h1

/-- The same for a family of functions that are not given as elements of the space of bounded continuous functions. -/
theorem Reg.of_family [CompleteSpace W] {n : ℕ} {f : (Fin n → ℂ) → α → W} {r M : ℝ} (hr : 0 < r)
    (hc : ∀ β ∈ ball 0 r, Continuous (f β)) (hM : ∀ β ∈ ball 0 r, ∀ a, ‖f β a‖ ≤ M)
    (hf : ∀ a, DifferentiableOn ℂ (fun β => f β a) (ball 0 r)) : Reg n fun β => toB (f β) :=
  Reg.of_pointwise (M := max M 0) hr
    (fun β hβ => norm_toB_le (le_max_right _ _) fun a => (hM β hβ a).trans (le_max_left _ _))
    fun a => (hf a).congr fun β hβ => toB_apply (hc β hβ) (hM β hβ) a

/-! ### Real variables -/

theorem ofReal_cons {n : ℕ} (s : ℝ) (β : Fin n → ℝ) :
    (fun i => ((Fin.cons s β : Fin (n+1) → ℝ) i : ℂ)) = Fin.cons (s:ℂ) fun i => (β i : ℂ) := by
  funext i; refine Fin.cases rfl (fun _ => rfl) i

theorem tendsto_ofReal {n : ℕ} : Tendsto (fun β : Fin n → ℝ => fun i => (β i : ℂ)) (𝓝 0) (𝓝 0) :=
  (continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)).tendsto' 0 0 (by funext i; simp)

/-- The mixed derivative at 0 in real variables of a function that is regular in complex variables. -/
theorem mixed_ofReal : ∀ {n : ℕ} {F : (Fin n → ℂ) → W}, Reg n F → mixed n (fun β : Fin n → ℝ => F fun i => (β i : ℂ)) = mixed n F
  | 0, F, _ => by change F _ = F _; congr 1
  | n+1, F, h => by
    have h1 : (fun β : Fin n → ℝ => d1 F fun i => (β i : ℂ)) =ᶠ[𝓝 0] d1 fun β : Fin (n+1) → ℝ => F fun i => (β i : ℂ) := by
      filter_upwards [tendsto_ofReal.eventually h.2.1] with β hβ
      have h2 : HasDerivAt (fun s : ℂ => F (Fin.cons s fun i => (β i : ℂ))) (d1 F fun i => (β i : ℂ)) ((0:ℝ):ℂ) := by
        rw [Complex.ofReal_zero]; exact hβ.hasDerivAt
      unfold d1
      simp only [ofReal_cons]
      have h3 := h2.scomp (0:ℝ) Complex.ofRealCLM.hasDerivAt
      rw [Complex.ofRealCLM_apply, Complex.ofReal_one, one_smul] at h3
      exact h3.deriv.symm
    exact (mixed_congr h1).symm.trans (mixed_ofReal h.der)

/-- The derivatives at 0 of the restriction to the real line of a function that is holomorphic near 0. -/
theorem iteratedDeriv_ofReal [CompleteSpace W] {n : ℕ} {g : ℂ → W} (h : ∀ᶠ z in 𝓝 0, DifferentiableAt ℂ g z) :
    iteratedDeriv n (fun x : ℝ => g x) 0 = iteratedDeriv n g 0 := by
  have h1 : Reg n fun β : Fin n → ℂ => g (∑ i, β i) := by
    refine Reg.of_differentiable ?_
    have h2 : Differentiable ℂ fun β : Fin n → ℂ => ∑ i, β i := Differentiable.fun_sum fun i _ => differentiable_apply i
    have h3 : Tendsto (fun β : Fin n → ℂ => ∑ i, β i) (𝓝 0) (𝓝 0) := h2.continuous.tendsto' _ _ (by simp)
    filter_upwards [h3.eventually h] with β hβ
    exact DifferentiableAt.comp (g := g) (f := fun β : Fin n → ℂ => ∑ i, β i) β hβ h2.differentiableAt
  rw [← mixed_sum, ← mixed_sum, ← mixed_ofReal h1]
  simp only [Complex.ofReal_sum]

end Holo

#print axioms Null.core
#print axioms Null.core_op
#print axioms Null.single
#print axioms Null.bilin_left
#print axioms Null.clm
#print axioms Null.mixed
#print axioms mixed_eq
#print axioms mixed_comp_sum
#print axioms Reg.of_contDiffAt
#print axioms Reg.of_differentiable
#print axioms Reg.of_pointwise
#print axioms Reg.of_family
#print axioms mixed_ofReal
#print axioms iteratedDeriv_ofReal
end XXZ.AnnalsGibbs.TBA.Taylor
end
