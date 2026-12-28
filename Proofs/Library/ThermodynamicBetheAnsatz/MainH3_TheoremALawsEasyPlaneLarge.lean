import AnnalsGibbs.ClaudeTBAMainHg
import AnnalsGibbs.ClaudeTBAMainF2
import AnnalsGibbs.ClaudeTBAMainHt

/-!
Statement file for Theorem A(i), (ii) (thm:main, 01_statement.tex, l. 122-143) for 0 ≤ Δ < 1, for an arbitrary sequence of laws.
The case -1 < Δ < 0, the last sentences of Definition 1.1, is `theorem_A_laws_easyPlane_original` in `ClaudeTBAMainH4`; here
`theorem_A_laws_easyPlane_large` is the version with the inputs for the translates w_i + iπ of the roots.

The table `pair`, `entry`, `theta`, `lenR`, `thetaR` is Definition 1.1 in `ClaudeTBAMainE`.  `Equil` is the solution of (4.22),
`rhoP` its densities ρ_j = T_jϑ_j and `pressP` its pressure, in `ClaudeTBAMainE2` and `ClaudeTBAMainE3`; `IsXP` is the function
X_{D_j} of (4.28), in `ClaudeTBAMainF2`.  The objects of the finite chain, the measures (1.3), (1.6) and the assertions (i),
(ii) are defined in `ClaudeTBAMainH`.  In the last row J of a finite table the types + and - have the numbers J and J+1.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Main
open Plane Regime
open scoped LogQuad
open Raw (strT)
open Asg (strT_map)
open Lim (wL cylP rootM zeta)
open Axis (Cyl)

universe u

/-! ### The dimensions D_j and the inputs -/

/-- D_j = u_j + v_j. -/
def lenD (α : ℝ) (j : ℕ) : ℕ := (pair α j).u + (pair α j).v

/-- φ_{D_j} = φ_U + φ_V - π = π(1 - σ_jd_j) - D_jπα, d_j = A_j - B_j, the phase of the length D_j. -/
def phaseD (α : ℝ) (j : ℕ) : ℝ := π * (1 - (pair α j).σ * ((pair α j).A - (pair α j).B)) - lenD α j * (π * α)

/-- (5.21) with (5.24) at w = x + i(π+y), for α = p/s: 𝒫 = (U + μ_s - μ_0)/2, U = ∂(ℋ + I_s), ∂ = ∂_x - i∂_y,
ℋ(w) = log|sinh(w/2)|, μ_0 - μ_s = (s/2)∫W(v)tanh(s(x+iy-v)/2)dv. -/
def limP (s : ℕ) (I : ℝ → ℝ → ℝ) (W : ℝ → ℝ) (x y : ℝ) : ℂ :=
  (1/2 : ℂ) * ((deriv (fun x' : ℝ => Real.log ‖Complex.sinh ((x' + (π + y : ℝ) * Complex.I) / 2)‖ + I x' y) x : ℝ) -
    Complex.I * (deriv (fun y' : ℝ => Real.log ‖Complex.sinh ((x + (π + y' : ℝ) * Complex.I) / 2)‖ + I x y') y : ℝ) -
      ((s/2 : ℝ) : ℂ) * ∫ v : ℝ, (W v : ℂ) * Complex.tanh (s * (x + y * Complex.I - v) / 2))

section Inputs
variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n)) (e : Bdry) {m : ∀ n, Ω n → ℕ}
  (w : ∀ n ω, Fin (m n ω) → ℂ ⊕ Bool)

/-- (5.23): (rL)⁻¹ Q'(w-η₀)/Q(w-η₀) → 𝒫(w), w = x + i(π+y), η₀ = iπα, in measure for the product of the law P_n and area, on
compact subsets of the strip |y| < c without the line x = 0. -/
def Limit523 (α c : ℝ) (p : ℝ → ℝ → ℂ) : Prop :=
  ∀ K : Set (ℝ × ℝ), IsCompact K → (∀ q ∈ K, |q.2| < c ∧ q.1 ≠ 0) → ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n => ∫⁻ ω, volume {q ∈ K | (hyperbolic α).Q (w n ω) (q.1 + (π + q.2 - π * α : ℝ) * Complex.I) = 0 ∨
      ε ≤ ‖deriv ((hyperbolic α).Q (w n ω)) (q.1 + (π + q.2 - π * α : ℝ) * Complex.I) /
        (hyperbolic α).Q (w n ω) (q.1 + (π + q.2 - π * α : ℝ) * Complex.I) / (e.r * (n+2) : ℕ) - p q.1 q.2‖} ∂P n)
      atTop (𝓝 0)

end Inputs

/-! ### Comparison with the library -/

section Compare
variable {α : ℝ}

theorem lenD_eq {j : ℕ} (hj : 1 ≤ j) : lenD α j = (row α j).u + (row α j).v := by
  obtain ⟨e1, -, -, e4, -⟩ := pair_eq α j hj
  unfold lenD; rw [e1, e4]

theorem arg_eq {j : ℕ} (hj : 1 ≤ j) (q : ℝ × ℝ) : (hyperbolic α).arg (lenD α j) (phaseD α j) q = Ang.wP α j q := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := pair_eq α j hj
  unfold Regime.arg phaseD Ang.wP Ang.phD
  rw [lenD_eq hj, e2, e3, e5]
  change _ + ((_ - _ * (π * α) : ℝ) : ℂ) * Complex.I = _
  unfold Step.d
  push_cast
  ring

theorem limP_eq (s : ℕ) (I : ℝ → ℝ → ℝ) (W : ℝ → ℝ) : limP s I W = Ang.calP (s : ℕ) I W := rfl

variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] [∀ n, DiscreteMeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  {e : Bdry} {m : ∀ n, Ω n → ℕ} {w : ∀ n ω, Fin (m n ω) → ℂ ⊕ Bool}

theorem F_lib (n : ℕ) (ω : Ω n) {r : ℕ} (h1 : 1 ≤ r) (q : ℝ × ℝ) (i j : ℕ) :
    Lim.fused ((e.toEnds (n+2)).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) (n+2)) (Lim.Qplane (w n ω)) (π*α) i j
        (Ang.wP α r q) =
      (hyperbolic α).F e (n+2) ((hyperbolic α).Q (w n ω)) i j ((hyperbolic α).arg (lenD α r) (phaseD α r) q) := by
  rw [arg_eq h1, ← fused_eq, ← Qplane_eq]; rfl

theorem edge_lib {r : ℕ} (h1 : 1 ≤ r) (q : ℝ × ℝ) :
    Ang.edgeH α 0 (Ang.wP α r q) = Real.log ‖(hyperbolic α).s ((hyperbolic α).arg (lenD α r) (phaseD α r) q / 2)‖ ∧
      Ang.edgeH α (lenD α r) (Ang.wP α r q) = Real.log ‖(hyperbolic α).s ((hyperbolic α).arg (lenD α r) (phaseD α r) q / 2 +
        lenD α r * ((hyperbolic α).t * Complex.I))‖ := by
  unfold Ang.edgeH
  rw [arg_eq h1, Nat.cast_zero, zero_mul, add_zero]
  exact ⟨rfl, rfl⟩

theorem limitABp_of {Λ : ℕ∞} {I : ℕ → ℝ → ℝ → ℝ}
    (hA : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ Λ → (hyperbolic α).Limit315A P e w (lenD α j) (phaseD α j) (π * (pair α j).B) (I j))
    (hB : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ Λ → (hyperbolic α).Limit315B P e w (lenD α j) (phaseD α j) (π * (pair α j).B) (I j)) :
    Ang.LimitABp Λ α I (fun L => P (L-2)) (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω =>
      Lim.fused ((e.toEnds L).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Lim.Qplane (w (L-2) ω)) (π*α) := by
  intro r h1 h2 K hK hK2 ε hε
  refine (tendsto_add_atTop_iff_nat 2).1 ?_
  have hK3 : ∀ q ∈ K, |q.2| < π * (pair α r).B := fun q hq => by rw [(pair_eq α r h1).2.2.2.2]; exact hK2 q hq
  have lim := (hA r h1 h2 K hK hK3 ε hε).add (hB r h1 h2 K hK hK3 ε hε)
  rw [add_zero] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim (fun _ => zero_le) fun n => ?_
  rw [← lintegral_add_left Measurable.of_discrete]
  refine lintegral_mono fun ω => (measure_mono fun q hq => ?_).trans (measure_union_le _ _)
  obtain ⟨hqK, hq⟩ := hq
  by_contra h3
  rw [mem_union, not_or] at h3
  obtain ⟨h3, h4⟩ := h3
  simp only [mem_ofPred_eq, not_and, not_or, not_le] at h3 h4
  obtain ⟨h3, h5⟩ := h3 hqK
  obtain ⟨h4, h6⟩ := h4 hqK
  obtain ⟨k1, k2⟩ := edge_lib (α := α) h1 q
  refine hq ?_
  rw [← lenD_eq h1, k1, k2]
  have e1 := F_lib (α := α) (e := e) (w := w) n ω h1 q 0 (lenD α r)
  have e2 := F_lib (α := α) (e := e) (w := w) n ω h1 q 1 (lenD α r + 1)
  exact ⟨⟨fun h => h3 (e1.symm.trans h), by rw [← e1] at h5; exact h5⟩, fun h => h4 (e2.symm.trans h),
    by rw [← e2] at h6; exact h6⟩

theorem limitDp_of {c : ℝ} {p : ℝ → ℝ → ℂ} (h : Limit523 P e w α c p) :
    Ang.LimitDp α c p (fun L => P (L-2)) (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω => Lim.Qplane (w (L-2) ω) := by
  intro K hK hK2 ε hε
  refine (tendsto_add_atTop_iff_nat 2).1 ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h K hK hK2 ε hε) (fun _ => zero_le) fun n => ?_
  refine lintegral_mono fun ω => measure_mono fun q hq => ⟨hq.1, ?_⟩
  by_contra h3
  rw [not_or, not_le] at h3
  obtain ⟨h3, h4⟩ := h3
  have e1 : wL (q.1, π + q.2) - ((π*α : ℝ) : ℂ) * Complex.I = q.1 + (π + q.2 - π * α : ℝ) * Complex.I := by
    unfold wL; push_cast; ring
  refine hq.2 ?_
  beta_reduce
  rw [e1]
  have e2 : Lim.Qplane (w (n+2-2) ω) = (hyperbolic α).Q (w n ω) := Qplane_eq (α := α) (w n ω)
  rw [e2]
  refine ⟨h3, ?_⟩
  have e3 : (((e.r * (n+2) : ℕ) : ℝ) : ℂ)⁻¹ * logDeriv ((hyperbolic α).Q (w n ω)) (q.1 + (π + q.2 - π * α : ℝ) * Complex.I) =
      deriv ((hyperbolic α).Q (w n ω)) (q.1 + (π + q.2 - π * α : ℝ) * Complex.I) /
        (hyperbolic α).Q (w n ω) (q.1 + (π + q.2 - π * α : ℝ) * Complex.I) / (e.r * (n+2) : ℕ) := by
    rw [logDeriv_apply, Complex.ofReal_natCast, div_eq_inv_mul _ ((e.r * (n+2) : ℕ) : ℂ)]
  rw [e3]; exact h4

/-- The string measure with another index set. -/
theorem strT_equiv {ι ι' X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (σ : ι ≃ ι') (μ : Measure X) (n : ι' → ℕ)
    (pt : ι' → ℕ → X → Y) (ρ : ι' → X → ℝ) :
    strT μ n pt ρ = strT μ (fun i => n (σ i)) (fun i => pt (σ i)) fun i => ρ (σ i) := by
  unfold strT
  ext s hs
  rw [Measure.sum_apply _ hs, Measure.sum_apply _ hs]
  exact (σ.tsum_eq fun i => (∑ k ∈ Finset.Icc 1 (n i), (μ.withDensity fun x => ENNReal.ofReal (ρ i x)).map (pt i k)) s).symm

section Data
variable (h0 : 0 < α) (h : α ≤ 1/2) {b z : ℝ} {l T H : ℕ → ℝ → ℝ} (hS : Equil α b z l T H)
include h0 h hS

theorem dens_list : Raw.Dn volume (fun j : {j // Listed α j} => (entry α j).u) (fun j => rhoP α z l T j) ∧
    HasSum (fun j : {j // Listed α j} => ((entry α j).u : ℝ) * ∫ x, rhoP α z l T j x) (nuE (len α) α b z) := by
  have hL := isLen_len h0 h
  have D := Dn_of_competitor hL (eqComp hL b z)
  obtain ⟨C, n1, -⟩ := equil_functionals h0 h hS
  have s1 := (sums_eq h0 h C).1.1
  have e1 : ∀ j : {j // Listed α j}, (entry α j).u = ((listEquiv h0 h j).1).len α := fun j => (entry_eq j.2).1
  have e2 : ∀ j : {j // Listed α j}, rhoP α z l T j = spd (rhoE (len α) α b z) (tauE (len α) α b z) (listEquiv h0 h j).1 :=
    fun j => rhoP_eq h0 h hS j.2
  refine ⟨⟨fun j hj => ?_, fun j hj => ?_, s1⟩, ?_⟩
  · rw [e2]; exact D.int (listEquiv h0 h j) (by rw [← e1]; exact hj)
  · rw [e2]; exact D.nonneg (listEquiv h0 h j) (by rw [← e1]; exact hj)
  · rw [← n1]; exact s1.hasSum

theorem target_list : strT volume (fun j : {j // Listed α j} => (entry α j).u)
    (fun j k x => (Sum.inl (((theta α j k : ℝ) : Circ), x) : Cyl)) (fun j => rhoP α z l T j) =
      (Plane.target α (len α) (rhoE (len α) α b z) (tauE (len α) α b z)).map fun p => (Sum.inl (p.2, p.1) : Cyl) := by
  have hs : Measurable fun p : ℝ × Circ => (Sum.inl (p.2, p.1) : Cyl) := measurable_inl.comp measurable_swap
  have e0 := strT_map volume (fun i : Sp (len α) => i.1.len α) (pt := fun i r (x : ℝ) => (x, ((angle α i.1 r : ℝ) : Circ)))
    (fun i => spd (rhoE (len α) α b z) (tauE (len α) α b z) i.1) (fun i k => measurable_id.prodMk measurable_const) hs
  unfold Plane.target
  rw [e0, strT_equiv (listEquiv h0 h)]
  have e1 : (fun j : {j // Listed α j} => (entry α j).u) = fun j => ((listEquiv h0 h j).1).len α :=
    funext fun j => (entry_eq j.2).1
  have e2 : (fun j : {j // Listed α j} => rhoP α z l T j) =
      fun j => spd (rhoE (len α) α b z) (tauE (len α) α b z) (listEquiv h0 h j).1 := funext fun j => rhoP_eq h0 h hS j.2
  have e3 : (fun (j : {j // Listed α j}) k x => (Sum.inl (((theta α j k : ℝ) : Circ), x) : Cyl)) =
      fun j k x => Sum.inl (((angle α (listEquiv h0 h j).1 k : ℝ) : Circ), x) := by
    funext j k x; rw [theta_eq j.2]; rfl
  rw [e1, e2, e3]

end Data

/-- The weak convergence on the sphere, for irrational and for rational angles. -/
theorem weak_plane [∀ n, IsProbabilityMeasure (P n)] (h0 : 0 < α) (h : α ≤ 1/2) {l T H : ℝ → ℝ → ℕ → ℝ → ℝ}
    (hS : ∀ b z, Equil α b z (l b z) (T b z) (H b z)) {b z ν : ℝ} (hz : z ≤ 0)
    (hd : HasDerivAt (fun z => pressP α b z (l b z)) (ν - 1/2) z) {X : ℕ → ℝ → ℝ} {I : ℕ → ℝ → ℝ → ℝ}
    (hX : ∀ j, 1 ≤ j → Reached α j → IsXP α (H b z) j (X j))
    (hI : ∀ j, 1 ≤ j → Reached α j → NormalData (π * (pair α j).B) (X j) (I j))
    (hw : (hyperbolic α).ConjInv w) (hν : RootNumber P e m ν)
    (hA : ∀ j, 1 ≤ j → Reached α j → (hyperbolic α).Limit315A P e w (lenD α j) (phaseD α j) (π * (pair α j).B) (I j))
    (hB : ∀ j, 1 ≤ j → Reached α j → (hyperbolic α).Limit315B P e w (lenD α j) (phaseD α j) (π * (pair α j).B) (I j))
    (h523 : ∀ J, StopsAt α J → Limit523 P e w α (π * (pair α J).B) (limP (lenD α J) (I J) fun x =>
      T b z J x - rhoP α z (l b z) (T b z) J x - rhoP α z (l b z) (T b z) (J+1) x)) :
    ∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => P (L-2) {ω | ε ≤
      |∫ q, f (zeta q) ∂(rootM (e.r * L) (cylP ∘ w (L-2) ω)) - ∫ q, f (zeta q) ∂((Plane.target α (len α)
        (rhoE (len α) α b z) (tauE (len α) α b z)).map fun p => (Sum.inl (p.2, p.1) : Cyl))|}) atTop (𝓝 0) := by
  have hr : ∀ {j : ℕ}, (j:ℕ∞) ≤ len α → Reached α j := fun {j} hj => (reached_iff h0 h j).2 hj
  have hD : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ len α → Ang.DataRow α b z j (I j) := fun j h1 h2 =>
    (normalData_iff h0 h (hS b z) h1 h2 (hX j h1 (hr h2)) _).1 (hI j h1 (hr h2))
  have e0 : (fun z => pressP α b z (l b z)) = fun z => Pr α b z := funext fun z => pressP_eq h0 h (hS b z)
  rw [e0] at hd
  have hL := limitABp_of (P := P) (e := e) (w := w) (Λ := len α) (fun j h1 h2 => hA j h1 (hr h2)) fun j h1 h2 => hB j h1 (hr h2)
  by_cases hi : Irrational α
  · have hN := (len_eq_top_iff h0 h).2 hi
    rw [hN] at hD hL ⊢
    have hI' := inf_of_irrational h0 h hi
    exact roots_irrational_ends (fun L => P (L-2)) hI' b z (fun j h1 => (hD j h1 le_top).harm)
      (fun j h1 => (hD j h1 le_top).zero) (fun j h1 => (hD j h1 le_top).normal) e (fun L => w (L-2))
      (fun L ω => hw.plane _ ω) (by rw [Ang.nuE_field hI' b hz hd]; exact hν.shift) hL
  · obtain ⟨J, hJ⟩ := ENat.ne_top_iff_exists.1 fun h1 => hi ((len_eq_top_iff h0 h).1 h1)
    have hJ' : Complete α J := IsLen.complete (hJ ▸ isLen_len h0 h)
    have hJ1 := hJ'.one_le
    obtain ⟨-, -, -, -, q1, q2⟩ := equil_functionals h0 h (hS b z)
    have h5 := limitDp_of (h523 J ((stopsAt_iff h0 h J).2 hJ'))
    rw [(q1 J hJ1 hJ.le).1, (q1 J hJ1 hJ.le).2, q2 J hJ, lenD_eq hJ1, (pair_eq α J hJ1).2.2.2.2, ← hJ] at h5
    rw [← hJ] at hD hL ⊢
    have e1 : nuE J α b z = ν := by linarith [(hasDerivAt_Pr_z hJ'.isLen b z).unique hd]
    exact roots_rational_ends (fun L => P (L-2)) hJ' b z (fun j h1 h2 => (hD j h1 h2).harm)
      (fun j h1 h2 => (hD j h1 h2).zero) (fun j h1 h2 => (hD j h1 h2).normal) e (fun L => w (L-2))
      (fun L ω => hw.plane _ ω) (by rw [e1]; exact hν.shift) hL h5

end Compare

/-! ### Theorem A(i), (ii) -/

section Laws
variable {α : ℝ} {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] [∀ n, DiscreteMeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] {e : Bdry} {m : ∀ n, Ω n → ℕ} {w : ∀ n ω, Fin (m n ω) → ℂ ⊕ Bool}
  {l T H : ℝ → ℝ → ℕ → ℝ → ℝ} {b z ν : ℝ} {X : ℕ → ℝ → ℝ} {I : ℕ → ℝ → ℝ → ℝ}

/-- **Theorem A(i), (ii), Δ = cos πα, 0 < α ≤ 1/2** (01_statement.tex, l. 126-142, (1.6)).  Let l, T, H solve (4.22) for all
b, z, let z ≤ 0 with P_z(b,z) = ν - 1/2, let ρ_j be the densities at (b,z) of the types recorded in Definition 1.1, X_{D_j} the
functions of (4.28), and I_{D_j} those of (3.16) in the strip |y| < πB_j (04_inversion.tex, l. 367-376).  Let the roots w_n(ω) of
a sequence of laws P_n be invariant under conjugation (Lemma 2.1), with νrL + o(L) roots, let both limits (3.15) (l. 358-366)
hold for the dimensions D_j of all rows, and, if α is rational and J is the last row, let (5.23) (11_resonance.tex, l. 260-263)
hold with 𝒫 of (5.21), in which μ_0 - μ_s is the integral (5.24) with W = T_J - ρ_J - ρ_{J+1}; this input contains
Proposition 5.6 (12_endpoints.tex, l. 6-13).  Then Σ_j u_j∫ρ_j = ν, in probability
μ_L ⟹ Σ_j Σ_{k=1}^{u_j} (x ↦ x + iθ_{j,k})_*(ρ_j dx) on ℂ/2πiℤ without loss of mass to infinity, and there are disjoint strings
of the recorded types that cover all but o(L) physical roots with maximum deviation tending to zero, whose centres of type j have
the limit density ρ_j, or 2ρ_j on x > 0 for open ends. -/
theorem theorem_A_laws_easyPlane (h0 : 0 < α) (h : α ≤ 1/2) (hS : ∀ b z, Equil α b z (l b z) (T b z) (H b z)) (hz : z ≤ 0)
    (hd : HasDerivAt (fun z => pressP α b z (l b z)) (ν - 1/2) z)
    (hX : ∀ j, 1 ≤ j → Reached α j → IsXP α (H b z) j (X j))
    (hI : ∀ j, 1 ≤ j → Reached α j → NormalData (π * (pair α j).B) (X j) (I j))
    (hw : (hyperbolic α).ConjInv w) (hν : RootNumber P e m ν)
    (hA : ∀ j, 1 ≤ j → Reached α j → (hyperbolic α).Limit315A P e w (lenD α j) (phaseD α j) (π * (pair α j).B) (I j))
    (hB : ∀ j, 1 ≤ j → Reached α j → (hyperbolic α).Limit315B P e w (lenD α j) (phaseD α j) (π * (pair α j).B) (I j))
    (h523 : ∀ J, StopsAt α J → Limit523 P e w α (π * (pair α J).B) (limP (lenD α J) (I J) fun x =>
      T b z J x - rhoP α z (l b z) (T b z) J x - rhoP α z (l b z) (T b z) (J+1) x)) :
    HasSum (fun j : {j // Listed α j} => ((entry α j).u : ℝ) * ∫ x, rhoP α z (l b z) (T b z) j x) ν ∧
    (hyperbolic α).RootsConverge P e w ((hyperbolic α).target (fun j : {j // Listed α j} => (entry α j).u)
      (fun j k => theta α j k) fun j => rhoP α z (l b z) (T b z) j) ∧
    ∃ S : ∀ n ω, Choice (fun j : {j // Listed α j} => (entry α j).u) (m n ω),
      (hyperbolic α).StringsCover P e w (fun j : {j // Listed α j} => (entry α j).u) (fun j k => theta α j k)
        (fun j => rhoP α z (l b z) (T b z) j) S := by
  obtain ⟨D, s⟩ := dens_list h0 h (hS b z)
  have e1 : nuE (len α) α b z = ν := by
    have e2 : (fun z => pressP α b z (l b z)) = fun z => Pr α b z := funext fun z => pressP_eq h0 h (hS b z)
    rw [e2] at hd
    have hL := isLen_len h0 h
    by_cases hi : Irrational α
    · have hN := (len_eq_top_iff h0 h).2 hi
      rw [hN] at hL ⊢
      exact Ang.nuE_field hL b hz hd
    · obtain ⟨J, hJ⟩ := ENat.ne_top_iff_exists.1 fun h1 => hi ((len_eq_top_iff h0 h).1 h1)
      rw [← hJ] at hL ⊢
      linarith [(hasDerivAt_Pr_z hL b z).unique hd]
  rw [e1] at s
  have k := weak_plane h0 h hS hz hd hX hI hw hν hA hB h523
  rw [← target_list h0 h (hS b z)] at k
  have h1 := roots_plane (α := α) (θ := fun (j : {j // Listed α j}) k => theta α j k) D k
  exact ⟨s, h1, strings_plane D h1⟩

/-- The conclusion at α from the convergence for the points w_i + iπ to the string measure at 1-α. -/
theorem laws_shift (h1 : 1/2 < α) {ρ : ℕ → ℝ → ℝ}
    (D : Raw.Dn volume (fun j : {j // Listed (1-α) j} => (entry (1-α) j).u) fun j => ρ j)
    (s : HasSum (fun j : {j // Listed (1-α) j} => ((entry (1-α) j).u : ℝ) * ∫ x, ρ j x) ν)
    (h5 : (hyperbolic (1-α)).RootsConverge P e (fun n ω i => shiftPi (w n ω i)) ((hyperbolic (1-α)).target
      (fun j : {j // Listed (1-α) j} => (entry (1-α) j).u) (fun j k => theta (1-α) j k) fun j => ρ j)) :
    HasSum (fun j : {j // Listed (1-α) j} => (lenR α j : ℝ) * ∫ x, ρ j x) ν ∧
    (hyperbolic α).RootsConverge P e w ((hyperbolic α).target (fun j : {j // Listed (1-α) j} => lenR α j)
      (fun j k => thetaR α j k) fun j => ρ j) ∧
    ∃ S : ∀ n ω, Choice (fun j : {j // Listed (1-α) j} => lenR α j) (m n ω),
      (hyperbolic α).StringsCover P e w (fun j : {j // Listed (1-α) j} => lenR α j) (fun j k => thetaR α j k)
        (fun j => ρ j) S := by
  have e1 : (fun j : {j // Listed (1-α) j} => lenR α j) = fun j : {j // Listed (1-α) j} => (entry (1-α) j).u :=
    funext fun j => ite_eq_right (not_le.2 h1)
  have e2 : ∀ (j : {j // Listed (1-α) j}) k, thetaR α j k = theta (1-α) j ((entry (1-α) j).u + 1 - k) + π :=
    fun j k => ite_eq_right (not_le.2 h1)
  have h6 := roots_shift (α := α) (θ := fun (j : {j // Listed (1-α) j}) k => thetaR α j k) e2 h5
  have e3 : ∀ j : {j // Listed (1-α) j}, lenR α j = (entry (1-α) j).u := fun j => congrFun e1 j
  rw [e1]
  simp only [e3]
  exact ⟨s, h6, strings_plane D h6⟩

/-- Theorem A(i), (ii), Δ = cos πα, 1/2 < α < 1 (`theorem_A_laws_easyPlane_original` in `ClaudeTBAMainH4`) with the inputs for the
translates w'_i = w_i + iπ ≡ -(iπ - w_i) of the roots.  The transformed chain has the roots iπ - w_i.  For open ends the roots
occur in pairs ±w and these are the same points.  For periodic ends the points w'_i are its roots at the opposite twist, and `e`
stands for the boundary terms with this twist. -/
theorem theorem_A_laws_easyPlane_large (h1 : 1/2 < α) (h2 : α < 1)
    (hS : ∀ b z, Equil (1-α) b z (l b z) (T b z) (H b z)) (hz : z ≤ 0)
    (hd : HasDerivAt (fun z => pressP (1-α) (-b) z (l (-b) z)) (ν - 1/2) z)
    (hX : ∀ j, 1 ≤ j → Reached (1-α) j → IsXP (1-α) (H (-b) z) j (X j))
    (hI : ∀ j, 1 ≤ j → Reached (1-α) j → NormalData (π * (pair (1-α) j).B) (X j) (I j))
    {w' : ∀ n ω, Fin (m n ω) → ℂ ⊕ Bool} (hw' : ∀ n ω i, w' n ω i = Sum.map (fun x => x + π * Complex.I) id (w n ω i))
    (hw : (hyperbolic (1-α)).ConjInv w') (hν : RootNumber P e m ν)
    (hA : ∀ j, 1 ≤ j → Reached (1-α) j →
      (hyperbolic (1-α)).Limit315A P e w' (lenD (1-α) j) (phaseD (1-α) j) (π * (pair (1-α) j).B) (I j))
    (hB : ∀ j, 1 ≤ j → Reached (1-α) j →
      (hyperbolic (1-α)).Limit315B P e w' (lenD (1-α) j) (phaseD (1-α) j) (π * (pair (1-α) j).B) (I j))
    (h523 : ∀ J, StopsAt (1-α) J → Limit523 P e w' (1-α) (π * (pair (1-α) J).B) (limP (lenD (1-α) J) (I J) fun x =>
      T (-b) z J x - rhoP (1-α) z (l (-b) z) (T (-b) z) J x - rhoP (1-α) z (l (-b) z) (T (-b) z) (J+1) x)) :
    HasSum (fun j : {j // Listed (1-α) j} => (lenR α j : ℝ) * ∫ x, rhoP (1-α) z (l (-b) z) (T (-b) z) j x) ν ∧
    (hyperbolic α).RootsConverge P e w ((hyperbolic α).target (fun j : {j // Listed (1-α) j} => lenR α j)
      (fun j k => thetaR α j k) fun j => rhoP (1-α) z (l (-b) z) (T (-b) z) j) ∧
    ∃ S : ∀ n ω, Choice (fun j : {j // Listed (1-α) j} => lenR α j) (m n ω),
      (hyperbolic α).StringsCover P e w (fun j : {j // Listed (1-α) j} => lenR α j) (fun j k => thetaR α j k)
        (fun j => rhoP (1-α) z (l (-b) z) (T (-b) z) j) S := by
  obtain rfl : w' = fun n ω i => shiftPi (w n ω i) := funext fun n => funext fun ω => funext fun i => hw' n ω i
  have h3 : 0 < 1 - α := by linarith
  have h4 : 1 - α ≤ 1/2 := by linarith
  obtain ⟨s, h5, -⟩ := theorem_A_laws_easyPlane h3 h4 hS hz hd hX hI hw hν hA hB h523
  exact laws_shift h1 (dens_list h3 h4 (hS (-b) z)).1 s h5

end Laws

#print axioms theorem_A_laws_easyPlane
#print axioms theorem_A_laws_easyPlane_large
end XXZ.AnnalsGibbs.TBA.Main
end
