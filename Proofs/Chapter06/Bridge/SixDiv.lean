import Bridge.Est
import StringsIX.LastActual
import AnnalsGibbs.ClaudeTBATruncN

/-!
(6.3) at rational angles, 13b_precision.tex:190-203: over every compact set the function Q at the vertex 0 has at most as many
zeros as F_{0,s}.

* `count_div`: this statement for the bases and the functions Q that are prescribed in 02_spectrum.tex:198-210, from
  `StringsIX.LastPair.physical`;
* `frontier_ne`: its two conditions on the boundary of the set, from the bounds `Trunc.LocalT` at the points of the boundary.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open Set Filter Metric
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Lim Trunc
open Har (PsiT)
open XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection (Prescribed Frame Values Coeff)
open XXZ.StringsIX (LastPair.vertex LastPair.transfer LastPair.safe)
open XXZ.Step70.Angles

/-- The number of the zeros of f ∘ φ in K is the number of the zeros of f in φ(K), for an analytic bijection φ with φ' ≠ 0. -/
theorem count_comp (f : ℂ → ℂ) (φ : ℂ ≃ ℂ) (hφ : ∀ z, AnalyticAt ℂ φ z) (hd : ∀ z, deriv φ z ≠ 0) (K : Set ℂ) :
    Rouche.count (fun z => f (φ z)) K = Rouche.count f (φ '' K) := by
  classical
  have h : MeromorphicOn (fun z => f (φ z)) K ↔ MeromorphicOn f (φ '' K) := by
    constructor
    · rintro h _ ⟨z, hz, rfl⟩
      exact (meromorphicAt_comp_iff_of_deriv_ne_zero (hφ z) (hd z)).1 (h z hz)
    · intro h z hz
      exact (meromorphicAt_comp_iff_of_deriv_ne_zero (hφ z) (hd z)).2 (h _ (mem_image_of_mem φ hz))
  unfold Rouche.count
  rw [← finsum_comp_equiv φ (f := fun w => MeromorphicOn.divisor f (φ '' K) w)]
  refine finsum_congr fun z => ?_
  have h1 : meromorphicOrderAt (fun z => f (φ z)) z = meromorphicOrderAt f (φ z) :=
    meromorphicOrderAt_comp_of_deriv_ne_zero (f := f) (hφ z) (hd z)
  rw [MeromorphicOn.divisor_def, MeromorphicOn.divisor_def, h1]
  exact if_congr (and_congr h (φ.injective.mem_set_image).symm) rfl rfl

/-- The map z ↦ (z+a)/2 from our rapidity to the spectral argument of StringsIX. -/
def half (a : ℂ) : ℂ ≃ₜ ℂ where
  toFun z := (z + a) / 2
  invFun v := 2 * v - a
  left_inv z := by ring
  right_inv v := by ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem count_half (f : ℂ → ℂ) (a : ℂ) (K : Set ℂ) :
    Rouche.count (fun z => f ((z + a) / 2)) K = Rouche.count f (half a '' K) := by
  refine count_comp f (half a).toEquiv (fun z => ?_) (fun z => ?_) K
  · change AnalyticAt ℂ (fun z => (z + a) / 2) z
    fun_prop (disch := norm_num)
  · change deriv (fun z => (z + a) / 2) z ≠ 0
    rw [deriv_div_const, deriv_add_const, deriv_id'']
    norm_num

/-- A nonzero constant factor does not change the number of the zeros. -/
theorem count_const (f : ℂ → ℂ) {C : ℂ} (hC : C ≠ 0) (K : Set ℂ) : Rouche.count (fun z => C * f z) K = Rouche.count f K := by
  classical
  have h : MeromorphicOn (fun z => C * f z) K ↔ MeromorphicOn f K := by
    refine forall₂_congr fun z _ => ⟨fun h => ?_, fun h => (analyticAt_const.meromorphicAt).mul h⟩
    have h1 := (analyticAt_const (v := C⁻¹)).meromorphicAt.mul h
    refine h1.congr (Eventually.of_forall fun w => ?_)
    change C⁻¹ * (C * f w) = f w
    rw [inv_mul_cancel_left₀ hC]
  unfold Rouche.count
  refine finsum_congr fun z => ?_
  have h1 : meromorphicOrderAt (fun z => C * f z) z = meromorphicOrderAt f z :=
    meromorphicOrderAt_mul_of_ne_zero analyticAt_const hC
  rw [MeromorphicOn.divisor_def, MeromorphicOn.divisor_def, h1, if_congr (and_congr_left' h) rfl rfl]

variable {M L s p : ℕ} {per : Bool} {t b d : ℝ} {V : Frame L M} {τ : Values L M} {q : Coeff L M}

/-- The vertex j of StringsIX at v is our vertex j at w = 2v. -/
theorem vertex_eq (per : Bool) (t b d : ℝ) (q : Fin (M+1) → ℂ) (v : ℂ) (j : ℕ) :
    LastPair.vertex per t (b, q) v j = Bax.poly Complex.sinh Complex.cosh q (Bridge.ends per b d) (2 * v + sh t j) := by
  have e : 2 * (Inversion.Reorder.Fusion.Twisted.grid t).u v j - (Inversion.Reorder.Fusion.Twisted.grid t).η =
      2 * v + sh t j := by
    change 2 * (v + j * (Complex.I * t)) - Complex.I * t = _
    unfold sh
    push_cast; ring
  unfold LastPair.vertex Inversion.Reorder.Fusion.Ends.sample
  rw [e]
  cases per <;> rfl

/-- The function F_{0,m} of StringsIX at v is ours at w = 2v. -/
theorem transfer_eq (per : Bool) (L : ℕ) (t b d : ℝ) (f : ℂ → ℂ) (i m : ℕ) (v : ℂ) :
    LastPair.transfer per L t d b f i (i+m) v =
      Inv.fusedT (Bridge.ends per b d) Complex.sinh Complex.cosh t L f i (i+m) (2 * v) := by
  unfold LastPair.transfer
  rw [Nat.add_sub_cancel_left]
  cases per
  · exact Bridge.spec_op t b d L v f i m
  · exact Bridge.spec_per t b L v f i m

/-- **(6.3) at rational angles**, t = πα with α = p/s in lowest terms: for the prescribed bases and functions Q, for every compact
set K and every shift a with Re(z+a) ≠ 0 on K, if Q at the vertices 0, …, s+1 and F_{0,s} have no zeros on ∂K, then
#{Q(· + a - it) = 0} ≤ #{F_{0,s}(· + a) = 0} in K, with multiplicities. -/
theorem count_div (h : Prescribed per L M p s t b d V τ q) (i : XXZ.Sector L M) (hs : 1 < s) (hp : p.Coprime s)
    (ht : (s:ℝ) * t = p * π) {n : ℕ} {r : Fin n → ℂ ⊕ Bool} {C : ℂ} (hC : C ≠ 0)
    (hr : ∀ w, Bax.poly Complex.sinh Complex.cosh (q i) (Bridge.ends per b d) w = C * Qplane r w)
    {K : Set ℂ} (hK : IsCompact K) {a : ℂ} (ha : ∀ z ∈ K, (z + a).re ≠ 0)
    (h1 : ∀ z ∈ frontier K, ∀ l ≤ s+1, Qplane r (z + a + sh t l) ≠ 0)
    (h2 : ∀ z ∈ frontier K, Inv.fusedT (Bridge.ends per b d) Complex.sinh Complex.cosh t L (τ i) 0 s (z + a) ≠ 0) :
    Rouche.count (fun z => Qplane r (z + a + sh t 0)) K ≤
      Rouche.count (fun z => Inv.fusedT (Bridge.ends per b d) Complex.sinh Complex.cosh t L (τ i) 0 s (z + a)) K := by
  have e2 : ∀ z : ℂ, 2 * ((z + a) / 2) = z + a := fun z => by ring
  have hv : ∀ z j, LastPair.vertex per t (b, q i) ((z + a) / 2) j = C * Qplane r (z + a + sh t j) := fun z j => by
    rw [vertex_eq per t b d, e2, hr]
  have hT : ∀ z, LastPair.transfer per L t d b (τ i) 0 s ((z + a) / 2) =
      Inv.fusedT (Bridge.ends per b d) Complex.sinh Complex.cosh t L (τ i) 0 s (z + a) := fun z => by
    have k := transfer_eq per L t b d (τ i) 0 s ((z + a) / 2)
    rw [zero_add, e2] at k
    exact k
  have hf : frontier (half a '' K) = half a '' frontier K := ((half a).image_frontier K).symm
  have k := XXZ.StringsIX.LastPair.physical h i hs hp ht (hK.image (half a).continuous) (K := half a '' K)
    (by
      rintro _ ⟨z, hz, rfl⟩ h0
      refine ha z hz ?_
      have h3 := congrArg (fun x : ℝ => 2 * x) h0
      change 2 * ((z + a) / 2).re = 2 * 0 at h3
      rw [mul_zero, ← e2 z, Complex.mul_re] at *
      simpa using h3)
    (by
      rw [hf]
      rintro _ ⟨z, hz, rfl⟩ j hj
      change LastPair.vertex per t (b, q i) ((z + a) / 2) j ≠ 0
      rw [hv]
      exact mul_ne_zero hC (h1 z hz j hj))
    (by
      rw [hf]
      rintro _ ⟨z, hz, rfl⟩
      change LastPair.transfer per L t d b (τ i) 0 s ((z + a) / 2) ≠ 0
      rw [hT]
      exact h2 z hz)
  rw [← count_half, ← count_half] at k
  simp only [hv, hT] at k
  rwa [count_const _ hC] at k

/-- The two conditions of `count_div` on the boundary of K follow from `Trunc.LocalT` at the points of the boundary. -/
theorem frontier_ne {h : ℕ → ℂ → ℂ} {Q : ℂ → ℂ} {F : ℕ → ℕ → ℂ → ℂ} {t ε η : ℝ} {ς w : ℂ} {u v : ℕ} (hu : 1 ≤ u) (hς : ς ≠ 0)
    (hQ : ∀ w, Q (w + (2 * (u+v : ℕ) * t : ℝ) * Complex.I) = ς * Q w) (hη : η < 1) (hl : LocalT h Q F t ς u v ε η w) :
    (∀ l ≤ u+v+1, Q (w + sh t l) ≠ 0) ∧ F 0 (u+v) w ≠ 0 := by
  refine ⟨fun l h1 => ?_, fun h0 => ?_⟩
  · rcases Nat.lt_or_ge (u+v) l with h4 | h4
    · obtain rfl : l = u+v+1 := by omega
      have e : w + sh t (u+v+1) = w + sh t 1 + (2 * (u+v : ℕ) * t : ℝ) * Complex.I := by unfold sh; push_cast; ring
      rw [e, hQ]
      exact mul_ne_zero hς (hl.1.1 1 (by omega))
    · exact hl.1.1 l h4
  · have h1 := hl.2.sum
    rw [h0, zero_div, zero_sub, norm_neg] at h1
    have h2 : 0 < ‖term h Q t u w * (1 + PsiT ς F u v w)‖ := norm_pos_iff.2 (mul_ne_zero hl.2.ne hl.2.one)
    nlinarith

#print axioms count_div
#print axioms frontier_ne

end XXZ.AnnalsGibbs.TBA.Bridge.Six
