import Bridge.TermFields
import StringsIX.SourceIXScalar

/-!
**(3.24) for the column with one extra site, the scalar identities `Plane.Term.TermData`, and (5.24), without a premise.**

StringsIX proves the fusion law of the columns with a variable highest weight at one site and, on the continued line, the law for
their eigenvalues E_m(t) = `Highest.Join.eigen` (`Join.scalar_fusion`, SourceIXScalar.lean), where m = D-1 is the height and all
additive arguments are shifted by t:
  E_1(t+(m+1)η) E_{m+1}(t) = E_0(t+(m+1)η) E_{m+2}(t) + δ(t+mη) E_0(t+(m+2)η) E_m(t).
There the column of height one stands at the end t+(m+1)η of the string of arguments, in (3.24) it stands at the end t.  Both laws
are expansions of the same continuant.

* `turn_fusion`: the law at the one end gives the law at the other end, for continuous functions if the zeros of E_0 are isolated.
* `numT_eigen`: N_D(y) = E_{D-1}(-(y+(D-1)η)/2) for all D ≥ 1.
* `three_actual`: (3.24) for the numerators N_D, for all D ≥ 2 and all y.
* `termData_actual`: the scalar identities `TermData`.
* `returns524_actual`: (5.24) for every rational angle α = p/s ∈ (0,1/2], every z and all b.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open Filter Set
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Bridge.Rows
open Plane Distinct.ColumnTrace
open XXZ.StringsIX.Highest (Branch Param Vec Space distinguished normPair Exchange.offset)
open XXZ.StringsIX.Highest.Ends
open XXZ.StringsIX.Highest.Join (eigen along scalar_fusion near_bulk regular_row raw_eq)
open XXZ.StringsIX.Resonance.Opp.Absolute (atMid atMid_line)
open XXZ.StringsIX.QtmClose (weights shift_physical shift_nonzero shift_eta)

/-! ### The two ends of the string of arguments -/

section Turn
/-- Two continuous functions that agree near t except at t agree at t. -/
theorem eq_of_punctured {F G : ℂ → ℂ} (hF : Continuous F) (hG : Continuous G) {t : ℂ} (h : ∀ᶠ x in 𝓝[≠] t, F x = G x) :
    F t = G t :=
  tendsto_nhds_unique_of_eventuallyEq ((hF.tendsto t).mono_left nhdsWithin_le_nhds)
    ((hG.tendsto t).mono_left nhdsWithin_le_nhds) h

/-- The algebra of one step of `turn_fusion`. -/
theorem turn_step {T0 T1 T3 T4 d0 d2 A B G2 G3 G4 H1 H2 H3 K0 K1 K2 : ℂ} (h3 : T3 ≠ 0)
    (ha : A * G3 = T3 * G4 + d2 * T4 * G2) (hb : A * H2 = T3 * H3 + d2 * T4 * H1) (hc : A * K1 = T3 * K2 + d2 * T4 * K0)
    (h : H1 * B = T1 * G2 + d0 * T0 * K0) (h' : H2 * B = T1 * G3 + d0 * T0 * K1) : H3 * B = T1 * G4 + d0 * T0 * K2 := by
  apply mul_left_cancel₀ h3
  linear_combination -B * hb + A * h' - d2 * T4 * h + T1 * ha + d0 * T0 * hc

/-- **The fusion recursion in the opposite order.**  Let E_1(t+(m+1)η) E_{m+1}(t) = E_0(t+(m+1)η) E_{m+2}(t) +
δ(t+mη) E_0(t+(m+2)η) E_m(t) for all m and t.  If the functions are continuous and the zeros of E_0 are isolated, then
E_{m+1}(t+η) E_1(t) = E_0(t+η) E_{m+2}(t) + δ(t) E_0(t) E_m(t+2η) for all m and t. -/
theorem turn_fusion {δ : ℂ → ℂ} {E : ℕ → ℂ → ℂ} {η : ℂ}
    (hB : ∀ (m : ℕ) (t : ℂ), E 1 (t + ((m:ℂ)+1)*η) * E (m+1) t =
      E 0 (t + ((m:ℂ)+1)*η) * E (m+2) t + δ (t + m*η) * E 0 (t + ((m:ℂ)+2)*η) * E m t)
    (hE : ∀ m, Continuous (E m)) (hδ : Continuous δ) (hn : ∀ (k : ℕ) (t : ℂ), ∀ᶠ x in 𝓝[≠] t, E 0 (x + k*η) ≠ 0) (m : ℕ) :
    ∀ t : ℂ, E (m+1) (t+η) * E 1 t = E 0 (t+η) * E (m+2) t + δ t * E 0 t * E m (t + 2*η) := by
  have hB0 (t : ℂ) : E 1 (t+η) * E 1 t = E 0 (t+η) * E 2 t + δ t * E 0 (t + 2*η) * E 0 t := by
    have h := hB 0 t
    rwa [Nat.cast_zero, zero_add (1:ℂ), zero_add (2:ℂ), zero_mul, add_zero, one_mul] at h
  have hc (k l : ℕ) : Continuous fun t => E 0 (t+η) * E k t + δ t * E 0 t * E l (t + 2*η) := by
    have h0 := hE 0; have hk := hE k; have hl := hE l; fun_prop
  have hl (k : ℕ) : Continuous fun t => E k (t+η) * E 1 t := by have h1 := hE 1; have hk := hE k; fun_prop
  induction m using Nat.twoStepInduction with
  | zero => intro t; rw [hB0 t]; ring
  | one =>
    intro t
    refine eq_of_punctured (hl 2) (hc 3 1) ?_
    filter_upwards [hn 2 t] with x hx
    have ha := hB 1 x
    have hb := hB0 (x+η)
    rw [Nat.cast_one, one_mul, show (1:ℂ)+1 = 2 by norm_num, show (1:ℂ)+2 = 3 by norm_num] at ha
    rw [show x+η+η = x + 2*η by ring, show x+η+2*η = x + 3*η by ring] at hb
    rw [Nat.cast_ofNat] at hx
    exact turn_step (K0 := 0) (K1 := E 0 (x + 2*η)) hx ha hb (by ring) (by ring) (by rw [hB0 x]; ring)
  | more m ih ih' =>
    intro t
    refine eq_of_punctured (hl (m+3)) (hc (m+4) (m+2)) ?_
    filter_upwards [hn (m+3) t] with x hx
    have a1 : x + (((m+2:ℕ):ℂ)+1)*η = x + ((m+3:ℕ):ℂ)*η := by push_cast; ring
    have b1 : x + η + (((m+1:ℕ):ℂ)+1)*η = x + ((m+3:ℕ):ℂ)*η := by push_cast; ring
    have b2 : x + η + ((m+1:ℕ):ℂ)*η = x + ((m+2:ℕ):ℂ)*η := by push_cast; ring
    have b3 : x + η + (((m+1:ℕ):ℂ)+2)*η = x + (((m+2:ℕ):ℂ)+2)*η := by push_cast; ring
    have c1 : x + 2*η + ((m:ℂ)+1)*η = x + ((m+3:ℕ):ℂ)*η := by push_cast; ring
    have c2 : x + 2*η + (m:ℂ)*η = x + ((m+2:ℕ):ℂ)*η := by push_cast; ring
    have c3 : x + 2*η + ((m:ℂ)+2)*η = x + (((m+2:ℕ):ℂ)+2)*η := by push_cast; ring
    have ha := hB (m+2) x
    have hb := hB (m+1) (x+η)
    have hc := hB m (x+2*η)
    rw [a1] at ha
    rw [b1, b2, b3] at hb
    rw [c1, c2, c3] at hc
    exact turn_step hx ha hb hc (ih x) (ih' x)

end Turn

/-! ### The numerators are the eigenvalues of `Highest.Join` -/

section Actual
variable {n : ℕ} {c : XXZ.StringsIX.Resonance.Model}

/-- The factors of the temperature sites in the fusion law are values of qtm_1. -/
theorem bulk_vacT (lam : Fin n → ℂ) (t : ℂ) (k : ℕ) : Step61.Site.Fusion.Spin.bulk (c.eta 0) (along c (toBeta (weights c) lam) t)
    (pairs n) k = vacT c lam (-2 * (t + k * c.eta 0)) := by
  have hs : (weights c).s = Complex.sinh := rfl
  unfold Step61.Site.Fusion.Spin.bulk vacT Distinct.ColumnTrace.vacuum
  refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
  unfold Distinct.phi along
  rw [hs]
  exact congrArg Complex.sinh (by ring)

/-- The eigenvalue at height zero. -/
theorem eigen_none {ζ : ℝ} (v : Branch c ζ n) (lam : Fin n → ℂ) (ε t : ℂ)
    (hn : v.line (ε, toBeta (weights c) lam) (distinguished c n) = 1) :
    eigen c v (ε, toBeta (weights c) lam) 0 t = vacT c lam (-2 * t) := by
  have e : along c (toBeta (weights c) lam) t = siteU c 0 lam (-2 * t) := by
    funext i; unfold along siteU shifted; push_cast; ring
  unfold eigen
  change raw c ε (t + Exchange.offset c ε) (along c (toBeta (weights c) lam) t) (v.line (ε, toBeta (weights c) lam))
    (distinguished c n) ζ 0 = _
  rw [e, raw_none, hn, mul_one]

/-- The eigenvalues are continuous in the spectral parameter. -/
theorem eigen_continuous {ζ : ℝ} (v : Branch c ζ n) (p : Param n) (m : ℕ) : Continuous (eigen c v p m) := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  have e : eigen c v p m = fun t => twist ζ m * XXZ.StringsIX.Highest.Join.fusedVector c ζ p m t (v.line p) (distinguished c n) :=
    funext fun t => raw_eq c ζ p m t (v.line p) (distinguished c n)
  rw [e]
  exact continuousAt_const.mul (regular_row c ζ p m (v.line p) (distinguished c n) t).continuousAt

/-- **The numerators N_D are the eigenvalues of the columns**: N_D(y) = E_{D-1}(-(y+(D-1)η)/2). -/
theorem numT_eigen {T₁ : (Fin n → ℂ) → ℂ → ℂ} (B : ∀ ζ : ℝ, Branch c ζ n) {lam : Fin n → ℂ} {ε : ℂ} {ζ : ℝ}
    (h1 : ∀ y, T₁ lam y = vacT c lam y) (hn : (B ζ).line (ε, toBeta (weights c) lam) (distinguished c n) = 1) (m : ℕ) (y : ℂ) :
    numT c T₁ B (m+1) lam ε ζ y = eigen c (B ζ) (ε, toBeta (weights c) lam) m (-(y + m * c.eta 0)/2) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [numT_one, h1, eigen_none _ _ _ _ hn]
    congr 1; push_cast; ring
  · unfold numT
    rw [ite_eq_right (by omega), Nat.add_sub_cancel]
    unfold eigen
    change _ = raw c ε (-(y + m * c.eta 0)/2 + Exchange.offset c ε) (along c (toBeta (weights c) lam) (-(y + m * c.eta 0)/2))
      ((B ζ).line (ε, toBeta (weights c) lam)) (distinguished c n) ζ m
    congr 1
    · unfold Exchange.offset; push_cast; ring
    · funext i; unfold shifted along; rw [shift_eta]; ring

/-- **(3.24) for the numerators at one point of the continued line**, from `Join.scalar_fusion` at this point. -/
theorem three_point {T₁ : (Fin n → ℂ) → ℂ → ℂ} (B : ∀ ζ : ℝ, Branch c ζ n) {lam : Fin n → ℂ} {ε : ℂ} {ζ : ℝ}
    (h1 : ∀ y, T₁ lam y = vacT c lam y) (hn : (B ζ).line (ε, toBeta (weights c) lam) (distinguished c n) = 1)
    (hf : ∀ (m : ℕ) (t : ℂ), eigen c (B ζ) (ε, toBeta (weights c) lam) 1 (t + ((m+1:ℕ):ℂ) * c.eta 0) *
        eigen c (B ζ) (ε, toBeta (weights c) lam) (m+1) t =
      Step61.Site.Fusion.Spin.bulk (c.eta 0) (along c (toBeta (weights c) lam) t) (pairs n) (m+1) *
          eigen c (B ζ) (ε, toBeta (weights c) lam) (m+2) t +
        detWeight c ε (t + Exchange.offset c ε + m * c.eta 0) *
          Step61.Site.Fusion.Spin.bulk (c.eta 0) (along c (toBeta (weights c) lam) t) (pairs n) (m+2) *
            eigen c (B ζ) (ε, toBeta (weights c) lam) m t) {D : ℕ} (hD : 2 ≤ D) (y : ℂ) : Three c T₁ B lam ε ζ D y := by
  obtain ⟨m, rfl⟩ : ∃ m, D = m+2 := ⟨D-2, by omega⟩
  set E := eigen c (B ζ) (ε, toBeta (weights c) lam) with hE
  have e0 (t : ℂ) (k : ℕ) :
      Step61.Site.Fusion.Spin.bulk (c.eta 0) (along c (toBeta (weights c) lam) t) (pairs n) k = E 0 (t + k * c.eta 0) := by
    rw [bulk_vacT, hE, eigen_none _ _ _ _ hn]
  have h := turn_fusion (δ := fun t => detWeight c ε (t + Exchange.offset c ε)) (E := E) (η := c.eta 0)
    (fun m t => by
      have h := hf m t
      rw [e0, e0] at h
      rw [show t + m * c.eta 0 + Exchange.offset c ε = t + Exchange.offset c ε + m * c.eta 0 by ring]
      push_cast at h
      exact h)
    (fun m => eigen_continuous _ _ m) (by unfold detWeight; fun_prop)
    (fun k t => (near_bulk c (toBeta (weights c) lam) k (pairs n) t).mono fun x hx => by rwa [e0] at hx)
    m (-(y + ((m:ℂ)+2) * c.eta 0)/2)
  have eT (u : ℂ) : T₁ lam u = E 0 (-u/2) := by
    rw [h1, hE, eigen_none _ _ _ _ hn]; congr 1; ring
  unfold Three
  rw [show m+2-1 = m+1 by omega, numT_eigen B h1 hn (m+1), numT_eigen B h1 hn 1, numT_eigen B h1 hn (m+2), numT_eigen B h1 hn m,
    eT, eT, ← hE]
  have a1 : -(y - c.eta 0 + ((m+1:ℕ):ℂ) * c.eta 0)/2 = -(y + ((m:ℂ)+2) * c.eta 0)/2 + c.eta 0 := by push_cast; ring
  have a2 : -(y + (((m+2:ℕ):ℂ)-1) * c.eta 0 + ((1:ℕ):ℂ) * c.eta 0)/2 = -(y + ((m:ℂ)+2) * c.eta 0)/2 := by push_cast; ring
  have a3 : -(y + ((m+2:ℕ):ℂ) * c.eta 0)/2 = -(y + ((m:ℂ)+2) * c.eta 0)/2 := by push_cast; ring
  have a4 : -(y + (((m+2:ℕ):ℂ)-2) * c.eta 0)/2 = -(y + ((m:ℂ)+2) * c.eta 0)/2 + c.eta 0 := by push_cast; ring
  have a5 : -(y - 2 * c.eta 0 + (m:ℂ) * c.eta 0)/2 = -(y + ((m:ℂ)+2) * c.eta 0)/2 + 2 * c.eta 0 := by ring
  rw [a1, a2, a3, a4, a5, h]
  have b1 : Raw.phiH (c.w - y - (((m+2:ℕ):ℂ)-1) * c.eta 0 - ε) * Raw.phiH (c.w - y - (((m+2:ℕ):ℂ)-3) * c.eta 0) =
      detWeight c ε (-(y + ((m:ℂ)+2) * c.eta 0)/2 + Exchange.offset c ε) := by
    unfold Raw.phiH detWeight Exchange.offset
    congr 2 <;> (push_cast; ring)
  rw [b1]
  ring

/-- **(3.24) for the numerators of the finite chain, without a premise**: for all λ near 0, all D ≥ 2, all y and all ε near 0. -/
theorem three_actual (c : XXZ.StringsIX.Resonance.Model) (z : ℝ) (n : ℕ) (B : ∀ ζ : ℝ, Branch c ζ n) :
    ∀ᶠ lam in 𝓝 (0 : Fin n → ℂ), ∀ ζ, ζ = z ∨ ζ = -z → ∀ D : ℕ, 2 ≤ D → ∀ y, ∀ᶠ ε in 𝓝 (0:ℂ),
      Three c (qtm c z n 1) B lam ε ζ D y := by
  have hb : Tendsto (fun lam : Fin n → ℂ => toBeta (weights c) lam) (𝓝 0) (𝓝 0) := by
    have := (toBeta_analytic (W := weights c) n 0).continuousAt.tendsto; rwa [toBeta_zero] at this
  have hp : Tendsto (fun lam : Fin n → ℂ => (((0:ℂ), toBeta (weights c) lam) : Param n)) (𝓝 0) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds hb
  have hs (ζ : ℝ) : ∀ᶠ lam in 𝓝 (0 : Fin n → ℂ), (∀ y, qtm c z n 1 lam y = vacT c lam y) →
      ∀ᶠ ε in 𝓝 (0:ℂ), ∀ D : ℕ, 2 ≤ D → ∀ y, Three c (qtm c z n 1) B lam ε ζ D y := by
    filter_upwards [hp.eventually ((B ζ).selected.and (scalar_fusion (B ζ))).eventually_nhds] with lam h h1
    have hq : Tendsto (fun ε : ℂ => ((ε, toBeta (weights c) lam) : Param n)) (𝓝 0) (𝓝 (0, toBeta (weights c) lam)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    filter_upwards [hq.eventually h] with ε hε D hD y
    exact three_point B h1 hε.1.normalized hε.2 hD y
  filter_upwards [hs z, hs (-z), qtm_vac c z n] with lam g1 g2 h1 ζ hζ D hD y
  rcases hζ with rfl | rfl
  exacts [(g1 h1).mono fun ε h => h D hD y, (g2 h1).mono fun ε h => h D hD y]
end Actual

/-! ### (5.24) -/

/-- **The scalar identities `TermData` of the finite chain with one extra site at x₀ + iπ, without a premise**, for every rational
angle α = p/s ∈ (0,1/2], every x₀ ≠ 0 and every number n of temperature pairs. -/
theorem termData_actual {c : XXZ.StringsIX.Resonance.Model} {α : ℝ} {J : ℕ} (hs : c.strip) (hα : c.t = π * α)
    (hsJ : c.s = Src.dimD α J) (z : ℝ) {x₀ : ℝ} (hx : x₀ ≠ 0) (n : ℕ) :
    ∃ (B : ∀ ζ : ℝ, Branch (atMid c x₀) ζ n) (U : Set (Fin n → ℂ)),
      Term.TermData α J c.p z x₀ n U (qtm (atMid c x₀) z n) (redT n (qtm (atMid c x₀) z n))
        (numT (atMid c x₀) (qtm (atMid c x₀) z n 1) B) := by
  have hw : (atMid c x₀).w = x₀ + π * Complex.I :=
    XXZ.StringsIX.Resonance.Model.returnModel_w c
      (by simpa [XXZ.StringsIX.Resonance.Opp.Primitive.shift] using hx)
  have hB (ζ : ℝ) : Nonempty (Branch (atMid c x₀) ζ n) :=
    XXZ.StringsIX.Highest.branch_exists (atMid c x₀) ζ hs.1 (atMid_line c hx) n
  exact ⟨fun ζ => (hB ζ).some, termData_of_three (c := atMid c x₀) hα hsJ hs.1 hw _ (three_actual (atMid c x₀) z n _)⟩

/-- **(5.24) for the chain at every rational angle α = p/s ∈ (0,1/2], for all real b and z, without a premise**:
μ_0(w) - μ_s(w) = (s/2)∫W(v) tanh(s(u-v)/2) dv for w = u + iπ, Re u ≠ 0, |Im u| < π/s, with W = T_J - ρ_J - τ. -/
theorem returns524_actual {c : XXZ.StringsIX.Resonance.Model} {α : ℝ} {J : ℕ} (hC : Complete α J) (hs : c.strip)
    (hα : c.t = π * α) (hsJ : c.s = Src.dimD α J) (b z : ℝ) : Returns524 c α J b z :=
  returns524_of_termData hC hs hα hsJ (fun _ hx n => by
    obtain ⟨B, U, h⟩ := termData_actual hs hα hsJ z hx n
    exact ⟨B, U, _, _, h⟩) b

#print axioms turn_fusion
#print axioms three_actual
#print axioms termData_actual
#print axioms returns524_actual
end XXZ.AnnalsGibbs.TBA.Bridge.Rows
end
