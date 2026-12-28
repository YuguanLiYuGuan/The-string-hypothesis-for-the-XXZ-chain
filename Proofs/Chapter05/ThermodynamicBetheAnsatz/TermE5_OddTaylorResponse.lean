import AnnalsGibbs.ClaudeTBATermE2
import AnnalsGibbs.ClaudeTBATermE4
import AnnalsGibbs.ClaudeTBAOdd

/-!
From the chain to (5.24) (12_endpoints.tex:217-238).

For k temperature pairs with λ_i = 2i sin(πα) β_i the linear equation of `TermData.terminal` and the terminal equation at the
source b of the table are the same algebraic relation between the source of the nonlinear equation and the response, in the
Banach algebra of bounded continuous functions of the row and the rapidity (`Resp`).  The source of the pairs vanishes at β = 0
and has in each β_i the derivative 4π sin(πα) e₁ s_α, that of the table in b.  Hence the derivative of first order in β_1, …, β_k
of δ_* log 𝒯_2(0) at β = 0 is the k-th derivative in b at b = 0 of the response (s_α * δh_1)(0) (`TermData.taylor`): "these
identities hold modulo each β_i²".  With (5.25) and analyticity this gives (5.24) (`odd_of_chain`).
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real Classical

namespace XXZ.AnnalsGibbs.TBA.Plane
open Src Fus Tay Taylor

namespace Term

/-! ### The algebra of bounded continuous functions of the row and the rapidity -/

section Alg
variable {J : ℕ}

/-- The value at the row i and the rapidity x. -/
def evA (i : Fin J) (x : ℝ) : TabC J →+* ℂ where
  toFun f := f i x
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem evA_cont (i : Fin J) (x : ℝ) : Continuous (evA i x) :=
  (evalCLM ℂ x).continuous.comp (continuous_apply i)

theorem exp_apply (f : TabC J) (i : Fin J) (x : ℝ) : (NormedSpace.exp f) i x = Complex.exp (f i x) := by
  have h := NormedSpace.map_exp (evA i x) (evA_cont i x) f
  rw [Complex.exp_eq_exp_ℂ]
  exact h

theorem mul_app (f g : TabC J) (i : Fin J) (x : ℝ) : (f * g) i x = f i x * g i x := rfl
theorem add_app (f g : TabC J) (i : Fin J) (x : ℝ) : (f + g) i x = f i x + g i x := rfl
theorem sub_app (f g : TabC J) (i : Fin J) (x : ℝ) : (f - g) i x = f i x - g i x := rfl
theorem neg_app (f : TabC J) (i : Fin J) (x : ℝ) : (-f) i x = -(f i x) := rfl
theorem one_app (i : Fin J) (x : ℝ) : (1 : TabC J) i x = 1 := rfl
theorem two_app (f : TabC J) (i : Fin J) (x : ℝ) : ((2:ℝ) • f) i x = 2 * f i x := by
  change (2:ℝ) • (f i x) = _
  rw [Complex.real_smul]; norm_num

/-- The constant tables β_j(z) and γ_j(z). -/
def bA₁ (α z : ℝ) (J : ℕ) : TabC J := fun i => const ℝ ((wt₁ α (i+1) z : ℝ) : ℂ)
def bA₂ (α z : ℝ) (J : ℕ) : TabC J := fun i => const ℝ ((wt₂ α (i+1) z : ℝ) : ℂ)

/-- The coefficient of e^{δl - δh} in B_*: -2 sinh(γ) e^{l⁰ - h⁰} (s/2) tanh(s(x₀-x)/2). -/
def wst (α : ℝ) (J : ℕ) (z x₀ x : ℝ) : ℝ :=
  -2 * Real.sinh ((row α J).gam z) * Real.exp (lP0 α z J - (row α J).refH z) *
    (per α J / 2 * Real.tanh (per α J * (x₀ - x) / 2))

/-- The table with `wst` in the terminal row and zero in the others. -/
def wA (α : ℝ) (J : ℕ) (z x₀ : ℝ) : TabC J := fun i => if (i:ℕ)+1 = J then toB fun x => ((wst α J z x₀ x : ℝ) : ℂ) else 0

theorem wA_apply (α : ℝ) (J : ℕ) (z x₀ : ℝ) (i : Fin J) (x : ℝ) :
    wA α J z x₀ i x = if (i:ℕ)+1 = J then ((wst α J z x₀ x : ℝ) : ℂ) else 0 := by
  unfold wA
  split_ifs
  · refine toB_apply (C := |2 * Real.sinh ((row α J).gam z) * Real.exp (lP0 α z J - (row α J).refH z) * (per α J / 2)|)
      ?_ (fun y => ?_) x
    · unfold wst
      exact Complex.continuous_ofReal.comp (continuous_const.mul (continuous_const.mul (tanh_cont.comp (by fun_prop))))
    · rw [Complex.norm_real, Real.norm_eq_abs]
      unfold wst
      have h1 : |Real.tanh (per α J * (x₀ - y) / 2)| ≤ 1 := (Real.abs_tanh_lt_one _).le
      rw [show -2 * Real.sinh ((row α J).gam z) * Real.exp (lP0 α z J - (row α J).refH z) *
        (per α J / 2 * Real.tanh (per α J * (x₀ - y) / 2)) = -(2 * Real.sinh ((row α J).gam z) *
          Real.exp (lP0 α z J - (row α J).refH z) * (per α J / 2)) * Real.tanh (per α J * (x₀ - y) / 2) by ring, abs_mul, abs_neg]
      exact mul_le_of_le_one_right (abs_nonneg _) h1
  · rfl

end Alg

/-! ### One row at one rapidity -/

section Row

/-- The numerator of q_j at e^{l_j} = e^{l_j⁰} E. -/
theorem num_shift (α z : ℝ) {j : ℕ} (hj : 1 ≤ j) (E : ℂ) :
    (if (row α j).d = 0 then 2 * (Real.cosh ((row α j).gam z) : ℂ) * ((Real.exp (lP0 α z j) : ℝ) * E) +
      2 * ((Real.exp (lP0 α z j) : ℝ) * E) ^ 2 else (Real.exp (lP0 α z j) : ℝ) * E) =
    (Real.exp ((row α j).refH z) : ℝ) * (wt₁ α j z * E + 2 * (wt₂ α j z * E ^ 2)) := by
  have h0 := ehP_shift α z hj 0
  have h1 := ehP_shift α z hj 1
  have h2 := ehP_shift α z hj (-1)
  unfold ehP at h0 h1 h2
  generalize ((Real.exp (lP0 α z j) : ℝ) : ℂ) = a at *
  generalize ((Real.exp ((row α j).refH z) : ℝ) : ℂ) = R at *
  generalize (wt₁ α j z : ℂ) = w₁ at *
  generalize (wt₂ α j z : ℂ) = w₂ at *
  generalize (Real.cosh ((row α j).gam z) : ℂ) = κ at *
  by_cases hd : (row α j).d = 0
  · rw [ite_eq_left hd] at h0 h1 h2 ⊢
    linear_combination (E/2 + E^2) * h1 + (E^2 - E/2) * h2 - (2*E^2) * h0
  · rw [ite_eq_right hd] at h0 h1 h2 ⊢
    linear_combination (E/2 + E^2) * h1 + (E^2 - E/2) * h2 - (2*E^2) * h0

/-- q_j = (β e^L + 2γ e^{2L}) e^{-H} for e^H = 1 - β - γ + β e^L + γ e^{2L}. -/
theorem qfP_shift (α z : ℝ) {j : ℕ} (hj : 1 ≤ j) {q E H : ℂ} (hq : q = (Real.exp (lP0 α z j) : ℝ) * E)
    (hH : Complex.exp H = 1 - wt₁ α j z - wt₂ α j z + wt₁ α j z * E + wt₂ α j z * E ^ 2) :
    qfP α z j q = (wt₁ α j z * E + 2 * (wt₂ α j z * E ^ 2)) * Complex.exp (-H) := by
  have hR : ((Real.exp ((row α j).refH z) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  have hE := Complex.exp_ne_zero H
  unfold qfP
  rw [hq, num_shift α z hj, ehP_shift α z hj, ← hH, mul_div_mul_left _ _ hR, Complex.exp_neg, div_eq_mul_inv]

/-- B_* = w e^L e^{-H} with the coefficient `wst`. -/
theorem BsP_shift (α z : ℝ) {J : ℕ} (hJ : 1 ≤ J) (x₀ x : ℝ) {q E H : ℂ} (hq : q = (Real.exp (lP0 α z J) : ℝ) * E)
    (hH : Complex.exp H = 1 - wt₁ α J z - wt₂ α J z + wt₁ α J z * E + wt₂ α J z * E ^ 2) :
    BsP α J z x₀ q x = (wst α J z x₀ x : ℝ) * E * Complex.exp (-H) := by
  have hR : ((Real.exp ((row α J).refH z) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  have hE := Complex.exp_ne_zero H
  unfold BsP wst
  rw [hq, ehP_shift α z hJ, ← hH, Complex.exp_neg, Real.exp_sub]
  push_cast at hR ⊢
  field_simp

end Row

/-! ### The equation of the response -/

section Response
variable {α : ℝ} {J : ℕ}

/-- 𝒦 as a real linear operator. -/
def KR (α : ℝ) (J : ℕ) : TabC J →L[ℝ] TabC J := (KC α J).restrictScalars ℝ

theorem KR_apply (f : TabC J) : KR α J f = KC α J f := rfl

/-- The nonlinear equation and the linear equation with the source B_*, written with q = e^l, in the form of `Resp`. -/
theorem resp_of {z x₀ : ℝ} {S L H C : TabC J} {q : Fin J → ℝ → ℂ} (hL : KC α J H + S = L)
    (hq : ∀ i x, q i x = (Real.exp (lP0 α z (i+1)) : ℝ) * Complex.exp (L i x))
    (hH : ∀ i x, Complex.exp (H i x) = 1 - wt₁ α (i+1) z - wt₂ α (i+1) z + wt₁ α (i+1) z * Complex.exp (L i x) +
      wt₂ α (i+1) z * Complex.exp (L i x) ^ 2)
    (hC : ∀ i x, C i x = qfP α z (i+1) (q i x) * KC α J C i x + if (i:ℕ)+1 = J then BsP α J z x₀ (q i x) x else 0) :
    Resp (KR α J) (bA₁ α z J) (bA₂ α z J) (wA α J z x₀) S H C := by
  have e2 : ∀ i x, (NormedSpace.exp ((2:ℝ) • L)) i x = Complex.exp (L i x) ^ 2 := fun i x => by
    rw [exp_apply, two_app, two_mul, Complex.exp_add, pow_two]
  constructor
  · rw [KR_apply, hL]
    funext i
    ext x
    unfold denA
    rw [exp_apply, hH, add_app, add_app, sub_app, sub_app, mul_app, mul_app, e2, exp_apply]
    rfl
  · rw [KR_apply, KR_apply, hL]
    funext i
    ext x
    unfold filA
    rw [add_app, mul_app, mul_app, mul_app, mul_app, add_app, two_app, mul_app, mul_app, e2, exp_apply, exp_apply, neg_app,
      hC, qfP_shift α z (by omega) (hq i x) (hH i x), wA_apply]
    congr 1
    split_ifs with hJ
    · have hq' := hq i x
      have hH' := hH i x
      rw [hJ] at hq' hH'
      exact BsP_shift α z (by omega) x₀ x hq' hH'
    · rw [zero_mul, zero_mul]

/-- d ↦ d - q⁰𝒦d is bijective, where q⁰ is the filling of the constant solution. -/
theorem KR_bij (hC : Complete α J) (z : ℝ) :
    Function.Bijective fun d : TabC J => d - (bA₁ α z J + (2:ℝ) • bA₂ α z J) * KR α J d := by
  have hd : ∀ j, dev α 0 z j = 0 := fun j => norm_le_zero_iff.1 (by
    have h := dev_norm hC.pos hC.le_half 0 z j
    rwa [abs_zero, mul_zero, zero_mul] at h)
  have hm : ∀ V : TabC J, mulQ α 0 z V = (bA₁ α z J + (2:ℝ) • bA₂ α z J) * V := fun V => by
    funext i
    ext x
    rw [mulQ_apply, lE_apply, hd, qP_shift α z (by omega), mul_app, add_app, two_app]
    congr 1
    change ((fl (wt₁ α (i+1) z) (wt₂ α (i+1) z) 0 : ℝ) : ℂ) = ((wt₁ α (i+1) z : ℝ) : ℂ) + 2 * ((wt₂ α (i+1) z : ℝ) : ℂ)
    unfold fl den
    rw [mul_zero, Real.exp_zero]
    push_cast
    ring_nf
  set Q := bA₁ α z J + (2:ℝ) • bA₂ α z J with hQ
  constructor
  · intro d d' h
    change d - Q * KC α J d = d' - Q * KC α J d' at h
    have e : ∀ {d g : TabC J}, d - Q * KC α J d = g → KC α J d = KC α J (mulQ α 0 z (KC α J d)) + KC α J g := fun {d g} h => by
      rw [hm, ← map_add, ← h, add_sub_cancel]
    have h1 := lin_unique hC 0 z (e h) (e rfl)
    rw [h1] at h
    exact sub_left_injective h
  · intro g
    obtain ⟨V, hV⟩ := lin_exists hC 0 z (KC α J g)
    refine ⟨g + Q * V, ?_⟩
    change g + Q * V - Q * KC α J (g + Q * V) = g
    have h1 : KC α J (g + Q * V) = V := by rw [map_add, ← hm, add_comm]; exact hV.symm
    rw [h1, add_sub_cancel_right]

end Response

/-! ### The chain and the table -/

section Sides
variable {n : ℕ} {α : ℝ} {J p : ℕ} {z x₀ : ℝ} {U : Set (Fin n → ℂ)} {T Tr : ℕ → (Fin n → ℂ) → ℂ → ℂ}
  {N : ℕ → (Fin n → ℂ) → ℂ → ℝ → ℂ → ℂ}

/-- The displacements λ_i = 2i sin(πα) β_i of the temperature pairs (08_easyplane.tex:307-308). -/
def lamT (α : ℝ) (β : Fin n → ℝ) : Fin n → ℂ := fun i => 2 * Complex.I * (Real.sin (π*α) : ℝ) * β i

theorem lamT_tendsto (α : ℝ) : Tendsto (lamT (n := n) α) (𝓝 0) (𝓝 0) := by
  unfold lamT
  exact Continuous.tendsto' (by fun_prop) 0 0 (by funext i; simp)

/-- The source B - 𝒦R of one temperature pair as a function of its inverse temperature. -/
def ST (α : ℝ) (J : ℕ) (t : ℝ) : TabC J := (srcP α J 1 0 (2 * Complex.I * (Real.sin (π*α) : ℝ) * t)).1

theorem ST_zero (α : ℝ) (J : ℕ) : ST α J 0 = 0 := by
  unfold ST
  rw [Complex.ofReal_zero, mul_zero, srcP_zero]; rfl

/-- The derivative of the source of a temperature pair is 4π sin(πα) e₁ s_α, the derivative in b of the source of the table. -/
theorem ST_deriv (hC : Complete α J) : HasDerivAt (ST α J) (srcC hC.pos J) 0 := by
  obtain ⟨s, h1, h2⟩ := srcP_deriv hC le_rfl hC.one_le 0
  have h3 := h2.thermal hC
  have g : HasDerivAt (fun t : ℝ => 2 * Complex.I * (Real.sin (π*α) : ℝ) * (t:ℂ)) (2 * Complex.I * (Real.sin (π*α) : ℝ)) 0 := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := (0:ℝ))).const_mul (2 * Complex.I * (Real.sin (π*α) : ℝ))
  have h4 : HasDerivAt (fun t : ℝ => srcP α J 1 0 (2 * Complex.I * (Real.sin (π*α) : ℝ) * (t:ℂ)))
      ((2 * Complex.I * (Real.sin (π*α) : ℝ)) • s) 0 := h1.scomp_of_eq (0:ℝ) g (by simp)
  rw [h3] at h4
  exact h4.fst

/-- The relations of the chain near zero displacement: the nonlinear equation for δh and the linear equation for δ_*h. -/
theorem chain_resp (H : TermData α J p z x₀ n U T Tr N) (hC : Complete α J) (hp : dimD α J * α = p) (hx₀ : x₀ ≠ 0) :
    ∀ᶠ lam in 𝓝 (0 : Fin n → ℂ), Resp (KR α J) (bA₁ α z J) (bA₂ α z J) (wA α J z x₀)
      (∑ i, (srcP α J 1 0 (lam i)).1) (PhiC α z J (XC α J p z (fun _ : Fin n => 1) (fun _ => 0) Tr lam))
      (dhS α J x₀ z T N lam) ∧ dlogT α x₀ z N lam = ellC α J (dhS α J x₀ z T N lam) := by
  have hL := hC.isLen
  have hk : ∀ ν : Fin n, 1 ≤ (fun _ : Fin n => 1) ν ∧ (fun _ : Fin n => 1) ν ≤ J := fun _ => ⟨le_rfl, hC.one_le⟩
  have F := family_plane H.base hC hp hk
  filter_upwards [H.terminal hC hp hx₀, F.elim, elimination_plane H.base hL hp hk, PhiC_XC H.base hC hp hk, H.base.good hL hk]
    with lam h1 h2 E h3 hG
  refine ⟨?_, h1.value⟩
  have ne := fun (i : Fin J) (x : ℝ) => row_ne H.base hL hp hk hG.1 hG.2 (j := i+1) (by omega) i.2 x
  have hq : ∀ (i : Fin J) (x : ℝ), elP α J p (fun _ : Fin n => 1) (fun _ => 0) Tr (i+1) lam x = (Real.exp (lP0 α z (i+1)) : ℝ) *
      Complex.exp (XC α J p z (fun _ : Fin n => 1) (fun _ => 0) Tr lam i x) := fun i x => by
    rw [XC_apply E]
    unfold dlP
    rw [Complex.exp_sub, Complex.exp_log (ne i x).1, Complex.ofReal_exp, mul_div_cancel₀ _ (Complex.exp_ne_zero _)]
  refine resp_of h2.symm hq (fun i x => ?_) fun i x => ?_
  · have h4 := ehP_shift α z (j := i+1) (by omega) (Complex.exp (XC α J p z (fun _ : Fin n => 1) (fun _ => 0) Tr lam i x))
    rw [← hq i x] at h4
    rw [h3]
    unfold dhP
    rw [Complex.exp_sub, Complex.exp_log (ne i x).2, h4, hP_zero α z (by omega), Complex.ofReal_exp,
      mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
  · rw [← h1.kernel]
    exact h1.rows i x

/-- The relations of the table near b = 0: the nonlinear equation for h(b) - h⁰ and the terminal equation for the response. -/
theorem table_resp (hC : Complete α J) (z x₀ : ℝ) : ∀ᶠ b in 𝓝 (0:ℝ), ∀ dl dh : ℕ → ℝ →ᵇ ℝ,
    (∀ j, 1 ≤ j → j ≤ J → (∀ x, dl j x = KP α J (fun i y => dh i y) j x) ∧
      ∀ x, dh j x = qP α z j (lE α b z j x) * dl j x + if j = J then Bst α J b z x₀ x else 0) →
    Resp (KR α J) (bA₁ α z J) (bA₂ α z J) (wA α J z x₀) (b • srcC hC.pos J) (PhiC α z J (wC α z J b))
      fun i => ofB (dh (i+1)) := by
  obtain ⟨r, hr, -, h2⟩ := PhiC_spec α z J
  filter_upwards [wC_eq hC z, (wC_tendsto hC z).eventually (Metric.ball_mem_nhds _ hr)] with b h1 hb dl dh hs
  have e : b • srcC hC.pos J = (b:ℂ) • srcC hC.pos J := by
    funext i; ext x; exact Complex.real_smul
  refine resp_of (L := wC α z J b) (q := fun i x => ((Real.exp (lE α b z (i+1) x) : ℝ) : ℂ)) (by rw [e]; exact h1.symm)
    (fun i x => ?_) (fun i x => ?_) fun i x => ?_
  · rw [lE_apply, wC_apply, Real.exp_add]; push_cast; ring
  · rw [h2 _ (mem_ball_zero_iff.1 hb), wC_apply, gC_ofReal]
    unfold phi
    rw [← Complex.ofReal_exp, Real.exp_log (den_pos (wt_wt α (i+1) z) _)]
    unfold den
    rw [two_mul, Real.exp_add]
    push_cast; ring
  · have hj1 : 1 ≤ (i:ℕ)+1 := by omega
    obtain ⟨s1, s2⟩ := hs (i+1) hj1 i.2
    have h3 : KC α J (fun i => ofB (dh (i+1))) i x = (dl (i+1) x : ℝ) := by
      rw [KC_apply hC.isLen _ i (f := fun j y => ((dh j y : ℝ) : ℂ)) fun _ _ => rfl, KPc_real hC hj1 i.2 (fun j y => dh j y), s1]
    rw [h3, qfP_real, ofB_apply, s2]
    push_cast
    congr 1
    split_ifs with hJ
    · rw [hJ, ← Complex.ofReal_exp, BsP_real hC]
    · exact Complex.ofReal_zero

/-- (s_α * f_1)(0) for a real table. -/
theorem ellC_real (hC : Complete α J) (dh : ℕ → ℝ →ᵇ ℝ) :
    ellC α J (fun i => ofB (dh (i+1))) = ((conv (sP α) (dh 1) 0 : ℝ) : ℂ) := by
  rw [ellC_apply, rowC_of _ le_rfl hC.one_le, cvC_ofB, ofB_apply, conv_sP hC.pos]

/-- **"These identities hold modulo each β_i²"** (12_endpoints.tex:236): for n temperature pairs with λ_i = 2i sin(πα) β_i the
mixed derivative of δ_* log 𝒯_2(0) of first order in β_1, …, β_n at zero is the n-th derivative at b = 0 of the response
(s_α * δh_1)(0) of the terminal equation of the table at the source b. -/
theorem TermData.taylor (H : TermData α J p z x₀ n U T Tr N) (hC : Complete α J) (hp : dimD α J * α = p) (hx₀ : x₀ ≠ 0)
    {dl dh : ℝ → ℕ → ℝ →ᵇ ℝ} (hs : ∀ᶠ b in 𝓝 (0:ℝ), ∀ j, 1 ≤ j → j ≤ J →
      (∀ x, dl b j x = KP α J (fun i y => dh b i y) j x) ∧
        ∀ x, dh b j x = qP α z j (lE α b z j x) * dl b j x + if j = J then Bst α J b z x₀ x else 0) :
    mixed n (fun β : Fin n → ℝ => dlogT α x₀ z N (lamT α β)) =
      iteratedDeriv n (fun b => ((conv (sP α) (dh b 1) 0 : ℝ) : ℂ)) 0 := by
  have hk : ∀ ν : Fin n, 1 ≤ (fun _ : Fin n => 1) ν ∧ (fun _ : Fin n => 1) ν ≤ J := fun _ => ⟨le_rfl, hC.one_le⟩
  have h1 := (lamT_tendsto (n := n) α).eventually (chain_resp H hC hp hx₀)
  have hP : Tendsto (PhiC α z J) (𝓝 0) (𝓝 0) := by
    have h2 := (closed hC z).smooth.continuousAt.tendsto
    rwa [(closed hC z).zero] at h2
  have hc0 : Tendsto (fun β : Fin n → ℝ => PhiC α z J (XC α J p z (fun _ : Fin n => 1) (fun _ => 0) Tr (lamT α β))) (𝓝 0) (𝓝 0) :=
    hP.comp ((XC_tendsto H.base hC hp hk).comp (lamT_tendsto α))
  have key := mixed_resp (w := wA α J z x₀) (KR_bij hC z) (ST_zero α J) (ST_deriv hC) n hc0
    (Cc := fun β : Fin n → ℝ => dhS α J x₀ z T N (lamT α β)) (h1.mono fun β h => h.1) (hP.comp (wC_tendsto hC z))
    (Ct := fun b i => ofB (dh b (i+1))) (by
      filter_upwards [table_resp hC z x₀, hs] with b h3 h4
      exact h3 _ _ h4) ((ellC α J).restrictScalars ℝ)
  rw [mixed_congr (h1.mono fun β h => h.2)]
  refine key.trans ?_
  congr 1
  funext b
  exact ellC_real hC (dh b)

end Sides

/-! ### The odd part of the endpoint potential -/

section Odd
variable {α : ℝ} {J p : ℕ} {z : ℝ} {D : ℝ → ℂ → ℂ}

/-- **(5.25)** for the eigenvalues at the extra site (12_endpoints.tex:38-71).  D(b, w̃) stands for
μ_0(w̃ + iπ; b, z) - μ_s(w̃ + iπ; b, z).  For each real x₀ ≠ 0, with the extra site at w = x₀ + iπ, and each number n of
temperature pairs there are eigenvalues with the scalar identities `TermData`, and the mixed derivative of δ_* log 𝒯_2(0) of first
order in the inverse temperatures β_1, …, β_n of the pairs at zero is the n-th derivative of D(b, x₀) at b = 0. -/
def OddTaylor (α : ℝ) (J p : ℕ) (z : ℝ) (D : ℝ → ℂ → ℂ) : Prop :=
  ∀ x₀ : ℝ, x₀ ≠ 0 → ∀ n : ℕ, ∃ (U : Set (Fin n → ℂ)) (T Tr : ℕ → (Fin n → ℂ) → ℂ → ℂ)
    (N : ℕ → (Fin n → ℂ) → ℂ → ℝ → ℂ → ℂ), TermData α J p z x₀ n U T Tr N ∧
      mixed n (fun β : Fin n → ℝ => dlogT α x₀ z N (lamT α β)) = iteratedDeriv n (fun b => D b x₀) 0

/-- "By (5.25) all Taylor coefficients agree at b = 0" (12_endpoints.tex:236-237): the derivatives of D(b, x₀) at b = 0 are those
of the response (s_α * δh_1)(0) of the terminal equation. -/
theorem OddTaylor.response (h525 : OddTaylor α J p z D) (hC : Complete α J) (hp : dimD α J * α = p)
    {dl dh : ℝ → ℝ → ℕ → ℝ →ᵇ ℝ}
    (hs : ∀ b x₀ : ℝ, x₀ ≠ 0 → ∀ j, 1 ≤ j → j ≤ J → (∀ x, dl b x₀ j x = KP α J (fun i y => dh b x₀ i y) j x) ∧
      ∀ x, dh b x₀ j x = qP α z j (lE α b z j x) * dl b x₀ j x + if j = J then Bst α J b z x₀ x else 0)
    {x₀ : ℝ} (hx : x₀ ≠ 0) (n : ℕ) : iteratedDeriv n (fun b => D b x₀) 0 =
      iteratedDeriv n (fun b => ((conv (sP α) (dh b x₀ 1) 0 : ℝ) : ℂ)) 0 := by
  obtain ⟨U, T, Tr, N, H, h2⟩ := h525 x₀ hx n
  rw [← h2]
  exact H.taylor hC hp hx (dl := fun b => dl b x₀) (dh := fun b => dh b x₀) (Eventually.of_forall fun b => hs b x₀ hx)

/-- **(5.24) from (5.25)** (12_endpoints.tex:145-238).  Let D(b, w̃), which stands for μ_0 - μ_s at w = w̃ + iπ, be real analytic
in b for real w̃ = x₀ ≠ 0 and holomorphic in w̃ on |Im w̃| < π/s on each side of Re w̃ = 0, and let (5.25) hold.  Then (5.24)
holds for all b and w̃. -/
theorem odd_of_chain (hC : Complete α J) (hp : dimD α J * α = p) (z : ℝ) {D : ℝ → ℂ → ℂ}
    (hb : ∀ x₀ : ℝ, x₀ ≠ 0 → AnalyticOnNhd ℝ (fun b => D b x₀) univ)
    (hw : ∀ b, DifferentiableOn ℂ (D b) {w | w.re ≠ 0 ∧ |w.im| < π / per α J}) (h525 : OddTaylor α J p z D)
    (b : ℝ) {w : ℂ} (h0 : w.re ≠ 0) (h1 : |w.im| < π / per α J) : D b w = oddP α J b z w := by
  choose dl dh hs _ _ using fun b x₀ => terminal_response hC b z x₀
  exact odd_of_taylor hC z (dl := dl) (dh := dh) (fun b x₀ _ => hs b x₀) hb hw
    (fun x₀ hx n => h525.response hC hp (fun b x₀ _ => hs b x₀) hx n) b h0 h1

end Odd

#print axioms odd_of_chain
#print axioms TermData.taylor
end Term
end XXZ.AnnalsGibbs.TBA.Plane

namespace XXZ.AnnalsGibbs.TBA.Ang
open Axis Lim Plane Smooth Seg Species Raw

variable {α : ℝ} {J : ℕ} {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)]
  (P : ∀ L, Measure (Ω L)) [∀ L, IsProbabilityMeasure (P L)]

/-- (5.23) with 𝒫 = (U + μ_s - μ_0)/2 as in (5.21), where D(b, w̃) stands for μ_0 - μ_s at w = w̃ + iπ, gives (5.23) with the
function 𝒫 of (5.21) and (5.24), if (5.25) holds for eigenvalues that satisfy the scalar identities at the extra site.  This is
the form of (5.23) in the theorems on the roots at rational angles. -/
theorem limitDp_of_chain (hJ : Complete α J) {p : ℕ} (hp : Src.dimD α J * α = p) {b z : ℝ} {I : ℝ → ℝ → ℝ} {R : ℕ → ℝ}
    {Q : ∀ L, Ω L → ℂ → ℂ} {D : ℝ → ℂ → ℂ} (hb : ∀ x₀ : ℝ, x₀ ≠ 0 → AnalyticOnNhd ℝ (fun b => D b x₀) univ)
    (hw : ∀ b, DifferentiableOn ℂ (D b) {w | w.re ≠ 0 ∧ |w.im| < π / per α J}) (h525 : Term.OddTaylor α J p z D)
    (h523 : LimitDp α (π * (row α J).c) (fun x y => (1/2 : ℂ) * (calU I x y - D b (wL (x, y)))) P R Q) :
    LimitDp α (π * (row α J).c) (calP ((row α J).u + (row α J).v : ℕ) I fun x =>
      TE α b z J x - rhoE J α b z J x - tauE J α b z x) P R Q := by
  refine LimitDp_congr (fun x y hy hx => ?_) h523
  rw [calP_odd, Term.odd_of_chain hJ hp z hb hw h525 b (w := wL (x, y)) (by rw [wL_re]; exact hx) (by
    rw [strip_width hJ] at hy
    have : (wL (x, y)).im = y := by simp [wL]
    rwa [this])]

/-- Theorem A(i) at rational angles 0 < α ≤ 1/2 from (3.15), (5.23) with 𝒫 = (U + μ_s - μ_0)/2 as in (5.21), and (5.25) in the
form of the paper: D(b, w̃) stands for μ_0 - μ_s at w = w̃ + iπ and the field z, and `h525` is (5.25) for eigenvalues that satisfy
the scalar identities of the fusion at the extra site. -/
theorem thmA_rational_chain (hJ : Complete α J) {p : ℕ} (hp : Src.dimD α J * α = p) {b z ν : ℝ}
    (hd : HasDerivAt (fun z => Pr α b z) (ν - 1/2) z) {I : ℕ → ℝ → ℝ → ℝ}
    (hI : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ (J:ℕ∞) →
      InnerProductSpace.HarmonicOnNhd (fun w : ℂ => I j w.re w.im) {w | |w.im| < π * (row α j).c})
    (hI0 : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ (J:ℕ∞) → ∀ x, I j x 0 = 0)
    (hId : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ (J:ℕ∞) → ∀ x, HasDerivAt (I j x) (π * XDf α (fun i => (hole α b z i).fn) j x) 0) (e : Ends)
    {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cylP (r L ω (σ i)) = reflCyl (cylP (r L ω i)))
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    (h315 : LimitABp J α I P (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω =>
      fused (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α))
    {D : ℝ → ℂ → ℂ}
    (h523 : LimitDp α (π * (row α J).c) (fun x y => (1/2 : ℂ) * (calU (I J) x y - D b (wL (x, y)))) P
      (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω => Qplane (r L ω))
    (hb : ∀ x₀ : ℝ, x₀ ≠ 0 → AnalyticOnNhd ℝ (fun b => D b x₀) univ)
    (hw : ∀ b, DifferentiableOn ℂ (D b) {w | w.re ≠ 0 ∧ |w.im| < π / per α J}) (h525 : Term.OddTaylor α J p z D) :
    (∑ j ∈ Finset.range J, ((row α (j+1)).u : ℝ) * ∫ x, rhoE J α b z (j+1) x) + ((row α J).v : ℝ) * ∫ x, tauE J α b z x = ν ∧
    (∀ i : Bool, ((Plane.target α J (rhoE J α b z) (tauE J α b z)).map fun p => (Sum.inl (p.2, p.1) : Cyl)) {Sum.inr i} = 0) ∧
    ((Plane.target α J (rhoE J α b z) (tauE J α b z)).map fun p => (Sum.inl (p.2, p.1) : Cyl)).real univ = ν ∧
    ∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |∫ q, f (zeta q) ∂(rootM (e.r * L) (cylP ∘ r L ω)) -
      ∫ q, f (zeta q) ∂((Plane.target α J (rhoE J α b z) (tauE J α b z)).map fun p => (Sum.inl (p.2, p.1) : Cyl))|})
        atTop (𝓝 0) := by
  exact thmA_rational P hJ hd hI hI0 hId e r hr hν h315 (limitDp_of_chain P hJ hp hb hw h525 h523)

#print axioms limitDp_of_chain
#print axioms thmA_rational_chain
end XXZ.AnnalsGibbs.TBA.Ang
end
