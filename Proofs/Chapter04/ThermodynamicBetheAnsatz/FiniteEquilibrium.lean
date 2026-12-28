import AnnalsGibbs.ClaudeTBAMainE
import AnnalsGibbs.ClaudeTBAPlaneX

/-!
Lemma 4.5 (08_easyplane.tex, l. 38-100): the equations (4.21)-(4.24) of the easy plane row by row and their solution on a finite
table.  Row j is stage j of Definition 1.1, `pair α j` = (u_j, A_j, σ_j, v_j, B_j), with c_j = B_j and d_j = A_j - B_j ≥ 0.  The
last row J has d_J = 0.  The derivatives in (4.23) and the constant solution (4.24) are in `ClaudeTBAMainE4`, the two forms of H
in `Main.holes_equil`. -/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal Classical

namespace XXZ.AnnalsGibbs.TBA.Main
open Plane

/-! ### Kernels and constants -/

/-- χ_D(z) = sinh(Dz/2)/sinh(z/2), with the value D at z = 0. -/
def chiP (z : ℝ) (D : ℕ) : ℝ := if z = 0 then D else Real.sinh (D*z/2) / Real.sinh (z/2)

/-- s_c(x) = sech(x/(2c))/(4πc). -/
def sK (c x : ℝ) : ℝ := 1 / (4*π*c) * (Real.cosh (x/(2*c)))⁻¹

/-- K_c(x) = sin(πc)/(2π(cosh x + cos πc)). -/
def KK₀ (c x : ℝ) : ℝ := Real.sin (π*c) / (2*π*(Real.cosh x + Real.cos (π*c)))

/-- s_c(x + iπy) + s_c(x - iπy) for |y| < c, the kernel with transform cosh(πyk)/cosh(πck). -/
def sKi (y c x : ℝ) : ℝ := Real.cos (π*y/(2*c)) * Real.cosh (x/(2*c)) /
  (2*π*c * (Real.sinh (x/(2*c))^2 + Real.cos (π*y/(2*c))^2))

/-- The kernel 𝒟_{c,d}(x) = ∫ s_d(x-y) [s_c(y + iπ(c-d)) + s_c(y - iπ(c-d))] dy, 0 < d < c. -/
def DK (c d x : ℝ) : ℝ := ∫ y, sK d (x-y) * sKi (c-d) c y

/-- (4.21), row j: (𝒦h)_j = σ_jσ_{j-1} s_{c_j} * h_{j-1} + s_{c_{j+1}} * h_{j+1} + δ_j 𝒟_{c_j,d_j} * h_j with δ_j = 1 for
0 < d_j < c_j and 0 otherwise.  The first term is absent for j = 1, the second one in the last row, where d_j = 0. -/
def KopP (α : ℝ) (h : ℕ → ℝ → ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  (if 2 ≤ j then (pair α j).σ * (pair α (j-1)).σ * ∫ y, sK (pair α j).B (x-y) * h (j-1) y else 0) +
  (if (pair α j).B < (pair α j).A then ∫ y, sK (pair α (j+1)).B (x-y) * h (j+1) y else 0) +
  (if 0 < (pair α j).A - (pair α j).B ∧ (pair α j).A - (pair α j).B < (pair α j).B then
    ∫ y, DK (pair α j).B ((pair α j).A - (pair α j).B) (x-y) * h j y else 0)

/-- h_j as a function of l_j: log(1+e^l) in an ordinary row, and (4.23), log(1 + 2cosh(γ)e^l + e^{2l}) with γ = (u+v)z/2, in the
last row. -/
def hP₀ (α z : ℝ) (j : ℕ) (l : ℝ) : ℝ :=
  if (pair α j).B < (pair α j).A then Real.log (1 + Real.exp l) else
    Real.log (1 + 2 * Real.cosh (((pair α j).u + (pair α j).v : ℕ)*z/2) * Real.exp l + Real.exp (2*l))

/-- (4.23): the fillings ϑ_± = (1 + e^{±l-γ})⁻¹, γ = (u+v)z/2, of the last row j; ς = 1 for ϑ_+ and ς = -1 for ϑ_-. -/
def thetaP (α z ς : ℝ) (j : ℕ) (l : ℝ) : ℝ := (1 + Real.exp (ς*l - ((pair α j).u + (pair α j).v : ℕ)*z/2))⁻¹

/-- q_j = ∂h_j/∂l_j: e^l/(1+e^l) in an ordinary row and 1 - ϑ_+ + ϑ_- in the last row. -/
def qP₀ (α z : ℝ) (j : ℕ) (l : ℝ) : ℝ :=
  if (pair α j).B < (pair α j).A then Real.exp l / (1 + Real.exp l) else 1 - thetaP α z 1 j l + thetaP α z (-1) j l

/-- (4.24): the constant solution at b = 0, 1 + e^{l⁰} = (χ_{u+v}/χ_v)² in an ordinary row, e^{l⁰} = χ_u/χ_v in the last. -/
def l0P (α z : ℝ) (j : ℕ) : ℝ :=
  if (pair α j).B < (pair α j).A then Real.log ((chiP z ((pair α j).u + (pair α j).v) / chiP z (pair α j).v)^2 - 1) else
    Real.log (chiP z (pair α j).u / chiP z (pair α j).v)

/-- (4.22) in row j at the point x: l = 4πb sin(πα) e₁s_α + 𝒦h, T = e₁s_α + 𝒦ᵀH with 𝒦ᵀ = Σ𝒦Σ, Σ = diag(σ_j), and H = qT. -/
def Eq422 (α b z : ℝ) (l T H : ℕ → ℝ → ℝ) (j : ℕ) (x : ℝ) : Prop :=
  l j x = (if j = 1 then 4*π*b*Real.sin (π*α) * sK α x else 0) + KopP α (fun i y => hP₀ α z i (l i y)) j x ∧
  T j x = (if j = 1 then sK α x else 0) + (pair α j).σ * KopP α (fun i y => (pair α i).σ * H i y) j x ∧
  H j x = qP₀ α z j (l j x) * T j x

/-! ### Comparison with the library -/

section Compare
variable {α : ℝ} {N : ℕ∞}

theorem chiP_eq : chiP = chi := rfl
theorem sK_eq : sK = sP := rfl
theorem KK₀_eq : KK₀ = KK := rfl
theorem sKi_eq : sKi = kap := rfl

theorem DK_eq {c d : ℝ} (hd : d < c) : DK c d = dP c d := by
  have e1 : min c d = d := min_eq_right hd.le
  have e2 : max c d = c := max_eq_left hd.le
  have e3 : |c - d| = c - d := abs_of_pos (sub_pos.2 hd)
  funext x
  have e4 : dP c d x = ∫ y, sP d (x - y) * kap (c - d) c y := by unfold dP; rw [e1, e2, e3]
  rw [e4, ← sK_eq, ← sKi_eq, DK]

theorem lt_iff_row (hL : IsLen α N) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) :
    ((pair α j).B < (pair α j).A ↔ ¬ (row α j).d = 0) ∧ ((pair α j).B < (pair α j).A ↔ (j:ℕ∞) < N) := by
  rw [lt_iff_d h1]
  rcases h2.lt_or_eq with h3 | h3
  · have := hL.d_pos j h1 h3
    exact ⟨⟨fun h => h.ne', fun _ => this⟩, ⟨fun _ => h3, fun _ => this⟩⟩
  · have := (hL.last j h3.symm).2
    exact ⟨⟨fun h => absurd this h.ne', fun h => absurd this h⟩, ⟨fun h => absurd this h.ne', fun h => absurd h3 h.ne⟩⟩

theorem KopP_eq (hL : IsLen α N) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) (h : ℕ → ℝ → ℝ) (x : ℝ) :
    KopP α h j x = KP α N h j x := by
  obtain ⟨-, e2, e3, -, e5⟩ := pair_eq α j h1
  obtain ⟨-, -, -, -, f5⟩ := pair_eq α (j+1) (Nat.succ_pos j)
  unfold KopP KP Plane.conv
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · by_cases h3 : 2 ≤ j
    · obtain ⟨-, -, g3, -, -⟩ := pair_eq α (j-1) (by omega)
      rw [ite_eq_left h3, ite_eq_left h3, e3, g3, e5, sK_eq]
    · rw [ite_eq_right h3, ite_eq_right h3]
  · rw [f5, sK_eq]
    exact if_congr (lt_iff_row hL h1 h2).2 rfl rfl
  · have e : (0 < (pair α j).A - (pair α j).B ∧ (pair α j).A - (pair α j).B < (pair α j).B) ↔ (row α j).sw := by
      rw [e2, e5]; rfl
    by_cases h3 : (row α j).sw
    · have h4 : (row α j).A - (row α j).c < (row α j).c := h3.2
      rw [ite_eq_left (e.2 h3), ite_eq_left h3, e2, e5, DK_eq h4, Step.d]
    · rw [ite_eq_right (fun h => h3 (e.1 h)), ite_eq_right h3]

theorem hP₀_eq (hL : IsLen α N) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) (z : ℝ) : hP₀ α z j = hP α z j := by
  obtain ⟨e1, -, -, e4, -⟩ := pair_eq α j h1
  funext l
  unfold hP₀ hP Step.gam
  rw [e1, e4]
  by_cases h3 : (pair α j).B < (pair α j).A
  · rw [ite_eq_left h3, ite_eq_right ((lt_iff_row hL h1 h2).1.1 h3)]
  · rw [ite_eq_right h3, ite_eq_left (not_not.1 fun h => h3 ((lt_iff_row hL h1 h2).1.2 h))]

theorem thetaP_eq {j : ℕ} (h1 : 1 ≤ j) (z l : ℝ) : thetaP α z 1 j l = thp α z j l ∧ thetaP α z (-1) j l = thm α z j l := by
  obtain ⟨e1, -, -, e4, -⟩ := pair_eq α j h1
  unfold thetaP thp thm Step.gam
  rw [e1, e4, one_mul, neg_one_mul]
  exact ⟨rfl, rfl⟩

theorem qP₀_eq (hL : IsLen α N) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) (z : ℝ) : qP₀ α z j = qP α z j := by
  funext l
  unfold qP₀ qP
  rw [(thetaP_eq h1 z l).1, (thetaP_eq h1 z l).2]
  by_cases h3 : (pair α j).B < (pair α j).A
  · rw [ite_eq_left h3, ite_eq_right ((lt_iff_row hL h1 h2).1.1 h3)]
  · rw [ite_eq_right h3, ite_eq_left (not_not.1 fun h => h3 ((lt_iff_row hL h1 h2).1.2 h))]

theorem l0P_eq (hL : IsLen α N) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) (z : ℝ) : l0P α z j = lP0 α z j := by
  obtain ⟨e1, -, -, e4, -⟩ := pair_eq α j h1
  unfold l0P
  rw [e1, e4, chiP_eq]
  by_cases h3 : (pair α j).B < (pair α j).A
  · rw [ite_eq_left h3, ← one_add_exp_lP0 α z h1 ((lt_iff_row hL h1 h2).1.1 h3), add_sub_cancel_left, Real.log_exp]
  · rw [ite_eq_right h3, ← exp_lP0_terminal α z h1 (not_not.1 fun h => h3 ((lt_iff_row hL h1 h2).1.2 h)), Real.log_exp]

theorem KP_congr' (hL : IsLen α N) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) {h h' : ℕ → ℝ → ℝ}
    (e : ∀ i : ℕ, 1 ≤ i → (i:ℕ∞) ≤ N → h i = h' i) (x : ℝ) : KP α N h j x = KP α N h' j x :=
  KP_congr (fun i h3 h4 y => congrFun (e i h3 h4) y) h1 h2 x

/-- The equations of row j are the equations (4.22) of the library. -/
theorem Eq422_iff (hL : IsLen α N) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) (b z : ℝ) (l T H : ℕ → ℝ → ℝ) (x : ℝ) :
    Eq422 α b z l T H j x ↔
      l j x = (if j = 1 then 4 * π * b * Real.sin (π * α) * sP α x else 0) + KP α N (fun i y => hP α z i (l i y)) j x ∧
      T j x = (if j = 1 then sP α x else 0) + KPt α N H j x ∧ H j x = qP α z j (l j x) * T j x := by
  have k1 := KP_congr' hL h1 h2 (h := fun i y => hP₀ α z i (l i y)) (h' := fun i y => hP α z i (l i y))
    (fun i h3 h4 => by rw [hP₀_eq hL h3 h4]) x
  have k2 := KP_congr' hL h1 h2 (h := fun i y => (pair α i).σ * H i y) (h' := fun i y => (row α i).σ * H i y)
    (fun i h3 h4 => by rw [(pair_eq α i h3).2.2.1]) x
  unfold Eq422 KPt
  rw [KopP_eq hL h1 h2, KopP_eq hL h1 h2, qP₀_eq hL h1 h2, (pair_eq α j h1).2.2.1, k1, k2, sK_eq]

end Compare

/-! ### The kernels of (4.21) -/

/-- **The kernels before (4.21)** (08_easyplane.tex, l. 39-57), with ĥ(k) = ∫ e^{ikx}h(x)dx: s_c has the transform 1/(2cosh(πck)),
K_c the transform sinh(πck)/sinh(πk), equal to c at k = 0, and 𝒟_{c,d} is the continuous integrable function with the
transform cosh(π(c-d)k)/(2cosh(πck)cosh(πdk)); it is positive. -/
theorem kernels_4_21 (k : ℝ) :
    (∀ c : ℝ, 0 < c → ∫ x : ℝ, Complex.exp (k*x*Complex.I) * sK c x = ((1 / (2 * Real.cosh (π*c*k)) : ℝ) : ℂ)) ∧
    (∀ c : ℝ, |c| < 1 → ∫ x : ℝ, Complex.exp (k*x*Complex.I) * KK₀ c x =
      ((if k = 0 then c else Real.sinh (π*c*k) / Real.sinh (π*k) : ℝ) : ℂ)) ∧
    ∀ c d : ℝ, 0 < d → d < c → Continuous (DK c d) ∧ Integrable (DK c d) ∧ (∀ x, 0 < DK c d x) ∧
      ∫ x : ℝ, Complex.exp (k*x*Complex.I) * DK c d x =
        ((Real.cosh (π*(c-d)*k) / (2 * Real.cosh (π*c*k) * Real.cosh (π*d*k)) : ℝ) : ℂ) := by
  refine ⟨fun c hc => ft_sP hc k, fun c hc => ft_KK hc k, fun c d hd hc => ?_⟩
  have hc0 := hd.trans hc
  rw [DK_eq hc]
  exact ⟨(den_dP hc0 hd).cont, (den_dP hc0 hd).int, dP_pos hc0 hd, fourier_dP hc0 hd k⟩

/-! ### Lemma 4.5 -/

/-- **Lemma 4.5 (lem:plane)** (08_easyplane.tex, l. 89-100).  For every compact K ⊂ (0,1/2] there are constants C, C' such that
for every α ∈ K whose algorithm stops at a stage J (α rational) and all real b, z the equations (4.22) in the rows 1, …, J have
a solution l, T, H with l_j - l⁰_j ∈ L² ∩ L^∞ and T_j ∈ L².  It is unique in this class; l_j - l⁰_j, T_j, H_j are real analytic
in (b,z) with values in every L^p, 1 ≤ p ≤ ∞, and l⁰_j is real analytic in z.  Moreover T_j > 0, ∂_b l_j = 4π sin(πα) σ_jT_j,
‖T_j‖ + ‖H_j‖ ≤ C, (4.25), and ‖l_j - l⁰_j‖ ≤ C'|b|, where ‖f‖ = ‖f‖₁ + ‖f‖_∞. -/
theorem lemma_4_5 {K : Set ℝ} (hK : IsCompact K) (hK' : K ⊆ Ioc 0 (1/2)) :
    ∃ C C' : ℝ, ∀ α ∈ K, ∀ J, StopsAt α J → ∃ l T H : ℝ × ℝ → ℕ → ℝ → ℝ,
      -- a solution in the class of the lemma
      (∀ b z j, 1 ≤ j → j ≤ J → (∀ x, Eq422 α b z (l (b,z)) (T (b,z)) (H (b,z)) j x) ∧
        MemLp (fun x => l (b,z) j x - l0P α z j) 2 ∧ MemLp (fun x => l (b,z) j x - l0P α z j) ⊤ ∧ MemLp (T (b,z) j) 2) ∧
      -- uniqueness in this class, for the equations almost everywhere
      (∀ b z, ∀ l' T' H' : ℕ → ℝ → ℝ, (∀ j, 1 ≤ j → j ≤ J → (∀ᵐ x, Eq422 α b z l' T' H' j x) ∧
          MemLp (fun x => l' j x - l0P α z j) 2 ∧ MemLp (fun x => l' j x - l0P α z j) ⊤ ∧ MemLp (T' j) 2) →
        ∀ j, 1 ≤ j → j ≤ J → l' j =ᵐ[volume] l (b,z) j ∧ T' j =ᵐ[volume] T (b,z) j ∧ H' j =ᵐ[volume] H (b,z) j) ∧
      -- real analyticity in (b,z) in the norms of L^p
      (∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] (j : ℕ), 1 ≤ j → j ≤ J →
        ∃ (h1 : ∀ q : ℝ × ℝ, MemLp (fun x => l q j x - l0P α q.2 j) p volume) (h2 : ∀ q : ℝ × ℝ, MemLp (T q j) p volume)
          (h3 : ∀ q : ℝ × ℝ, MemLp (H q j) p volume), AnalyticOnNhd ℝ (fun q => (h1 q).toLp _) univ ∧
            AnalyticOnNhd ℝ (fun q => (h2 q).toLp _) univ ∧ AnalyticOnNhd ℝ (fun q => (h3 q).toLp _) univ) ∧
      (∀ j, 1 ≤ j → j ≤ J → AnalyticOnNhd ℝ (fun z => l0P α z j) univ) ∧
      -- positivity, (4.25) and the bound for l - l⁰
      ∀ b z j, 1 ≤ j → j ≤ J → (∀ x, 0 < T (b,z) j x) ∧
        (∀ x, HasDerivAt (fun b => l (b,z) j x) (4*π*Real.sin (π*α) * ((pair α j).σ * T (b,z) j x)) b) ∧
        eLpNorm (T (b,z) j) 1 + eLpNorm (T (b,z) j) ⊤ + (eLpNorm (H (b,z) j) 1 + eLpNorm (H (b,z) j) ⊤) ≤ ENNReal.ofReal C ∧
        eLpNorm (fun x => l (b,z) j x - l0P α z j) 1 + eLpNorm (fun x => l (b,z) j x - l0P α z j) ⊤ ≤
          ENNReal.ofReal (C' * |b|) := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, 0, fun α h => absurd h (notMem_empty α)⟩
  obtain ⟨α₀, hα₀, hmin⟩ := hK.exists_isLeast hne
  refine ⟨4 * bdC α₀, 8 * π * bdC α₀, fun α hα J hJ => ?_⟩
  have h := (stopsAt_iff (hK' hα).1 (hK' hα).2 J).1 hJ
  have hL := h.isLen
  have hb : bdC α ≤ bdC α₀ := bdC_anti (hK' hα₀).1 (hmin hα)
  have hB : 0 < bdC α := bdC_pos α
  have cast : ∀ {j : ℕ}, j ≤ J → (j:ℕ∞) ≤ (J:ℕ∞) := fun h => by exact_mod_cast h
  obtain ⟨w, T, H, e1, e2, e3, e4, e5⟩ := Plane.lemma_4_5 h
  have e0 : ∀ {j : ℕ}, 1 ≤ j → j ≤ J → ∀ z, l0P α z j = lP0 α z j := fun h1 h2 z => l0P_eq hL h1 (cast h2) z
  have f1 : ∀ {j : ℕ}, 1 ≤ j → j ≤ J → ∀ q : ℝ × ℝ, (fun x => lP0 α q.2 j + (w j q).fn x - l0P α q.2 j) = (w j q).fn :=
    fun h1 h2 q => by funext x; rw [e0 h1 h2, add_sub_cancel_left]
  refine ⟨fun q j x => lP0 α q.2 j + (w j q).fn x, fun q j => (T j q).fn, fun q j => (H j q).fn, fun b z j h1 h2 => ?_,
    fun b z l' T' H' hs j h1 h2 => ?_, fun p _ j h1 h2 => ?_, fun j h1 h2 => ?_, fun b z j h1 h2 => ?_⟩
  · refine ⟨fun x => (Eq422_iff hL h1 (cast h2) b z _ _ _ x).2
      ⟨(e1 b z).nl j h1 (cast h2) x, (e1 b z).lin j h1 (cast h2) x, (e1 b z).hole j h1 (cast h2) x⟩, ?_, ?_,
      (T j (b,z)).memLp (by norm_num)⟩
    · rw [f1 h1 h2 (b,z)]; exact (w j (b,z)).memLp (by norm_num)
    · rw [f1 h1 h2 (b,z)]; exact (w j (b,z)).memLp le_top
  · refine e2 b z l' T' H' (fun i h3 h4 => ?_) (fun i h3 h4 => ?_) j h1 h2
    · have := (hs i h3 h4).2; simp only [e0 h3 h4] at this; exact this
    · have h5 : ∀ᵐ x, _ := (hs i h3 h4).1.mono fun x hx => (Eq422_iff hL h3 (cast h4) b z l' T' H' x).1 hx
      exact ⟨h5.mono fun x hx => hx.1, h5.mono fun x hx => hx.2.1, h5.mono fun x hx => hx.2.2⟩
  · have h1' : ∀ q : ℝ × ℝ, MemLp (fun x => lP0 α q.2 j + (w j q).fn x - l0P α q.2 j) p volume := fun q => by
      rw [f1 h1 h2 q]; exact (w j q).memLp Fact.out
    refine ⟨h1', fun q => (T j q).memLp Fact.out, fun q => (H j q).memLp Fact.out, ?_,
      (BInt.toLp p).comp_analyticOnNhd (e3 j).2.1, (BInt.toLp p).comp_analyticOnNhd (e3 j).2.2⟩
    have f2 : (fun q : ℝ × ℝ => (h1' q).toLp _) = fun q => BInt.toLp p (w j q) := by
      funext q
      exact MemLp.toLp_congr (h1' q) ((w j q).memLp Fact.out) (Eventually.of_forall fun x => congrFun (f1 h1 h2 q) x)
    rw [f2]; exact (BInt.toLp p).comp_analyticOnNhd (e3 j).1
  · rw [funext (e0 h1 h2)]; exact e4 j h1
  · obtain ⟨a1, a2, a3, a4, a5⟩ := e5 b z j h1 h2
    refine ⟨fun x => (a1 x).1, fun x => ?_, ?_, ?_⟩
    · have h3 := (((BoundedContinuousFunction.evalCLM ℝ x).comp BInt.incl).hasFDerivAt.comp_hasDerivAt b a2).const_add
        (lP0 α z j)
      refine h3.congr_deriv ?_
      rw [(pair_eq α j h1).2.2.1]
      change (4 * π * Real.sin (π * α) * (row α j).σ) * (T j (b, z)).fn x = _
      ring
    · refine (add_le_add (normLI_le _ (a3.trans hb)) (normLI_le _ (a4.trans hb))).trans (le_of_eq ?_)
      have h4 : 0 ≤ 2 * bdC α₀ := by linarith
      rw [← ENNReal.ofReal_add h4 h4]; congr 1; ring
    · have h4 : ‖w j (b, z)‖ ≤ 4 * π * bdC α₀ * |b| := by
        refine a5.trans ?_
        change 4 * π * Real.sin (π * α) * bdC α * |b| ≤ _
        have h7 : 0 ≤ Real.sin (π * α) := Real.sin_nonneg_of_nonneg_of_le_pi (by have := h.pos; positivity)
          (by have := h.le_half; have := Real.pi_pos; nlinarith)
        have h8 : 4 * π * Real.sin (π * α) * bdC α ≤ 4 * π * 1 * bdC α₀ := by have := Real.sin_le_one (π * α); gcongr
        calc _ ≤ 4 * π * 1 * bdC α₀ * |b| := mul_le_mul_of_nonneg_right h8 (abs_nonneg _)
          _ = _ := by ring
      simp only [f1 h1 h2 (b,z)]
      refine (normLI_le _ h4).trans (le_of_eq ?_)
      congr 1; ring

/-! ### The equilibrium solution for all 0 < α ≤ 1/2 -/

/-- The equilibrium solution at (α, b, z), for a finite or an infinite list: l, T, H satisfy (4.22) at every point of every row
that is reached, the l_j are measurable with sup_j ‖l_j - l⁰_j‖_∞ < ∞, and the T_j are nonnegative and integrable.  For
rational α this is the class of Lemma 4.5 with the equations at every point (`Main.equil_iff_lemma_4_5`).  For irrational α the
solution is also in the class of 08_easyplane.tex, l. 405-406, by the bounds in `equilibrium_solution`. -/
structure Equil (α b z : ℝ) (l T H : ℕ → ℝ → ℝ) : Prop where
  eq : ∀ j, 1 ≤ j → Reached α j → ∀ x, Eq422 α b z l T H j x
  meas : ∀ j, 1 ≤ j → Reached α j → Measurable (l j)
  bdd : ∃ C, ∀ j, 1 ≤ j → Reached α j → ∀ x, |l j x - l0P α z j| ≤ C
  int : ∀ j, 1 ≤ j → Reached α j → Integrable (T j)
  nonneg : ∀ j, 1 ≤ j → Reached α j → ∀ x, 0 ≤ T j x

section Equil
variable {α : ℝ} (h0 : 0 < α) (h : α ≤ 1/2) (b z : ℝ)
include h0 h

/-- The solution constructed in the library. -/
theorem equil_lib : Equil α b z (fun j => lE α b z j) (TE α b z) (fun j => (hole α b z j).fn) where
  eq j h1 h2 x := by
    have hr := (reached_iff h0 h j).1 h2
    have hs := planeSol h0 h b z
    exact (Eq422_iff (isLen_len h0 h) h1 hr b z _ _ _ x).2 ⟨hs.nl j h1 hr x, hs.lin j h1 hr x, hs.hole j h1 hr x⟩
  meas j _ _ := (lE α b z j).continuous.measurable
  bdd := ⟨4 * π * Real.sin (π * α) * |b| * bdC α, fun j h1 h2 x => by
    rw [l0P_eq (isLen_len h0 h) h1 ((reached_iff h0 h j).1 h2), lE_apply, add_sub_cancel_left]
    exact ((dev α b z j).abs_le_norm x).trans (dev_norm h0 h b z j)⟩
  int j _ _ := (tot α b z j).integrable
  nonneg j _ _ := tot_nonneg h0 h b z j

variable {b z} {l T H : ℕ → ℝ → ℝ}

theorem Equil.ae (hS : Equil α b z l T H) : PlaneSolAE α (len α) b z l T H := by
  have hL := isLen_len h0 h
  have hr : ∀ {j : ℕ}, (j:ℕ∞) ≤ len α → Reached α j := fun {j} hj => (reached_iff h0 h j).2 hj
  have he : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ len α → ∀ x, _ := fun j h1 h2 x =>
    (Eq422_iff hL h1 h2 b z l T H x).1 (hS.eq j h1 (hr h2) x)
  obtain ⟨C, hC⟩ := hS.bdd
  refine ⟨fun j h1 h2 => LL.of_bm ⟨(hS.meas j h1 (hr h2)).sub_const _, C, fun x => ?_⟩,
    fun j h1 h2 => LL.of_int (hS.int j h1 (hr h2)), fun j h1 h2 => ae_of_all _ fun x => (he j h1 h2 x).1,
    fun j h1 h2 => ae_of_all _ fun x => (he j h1 h2 x).2.1, fun j h1 h2 => ae_of_all _ fun x => (he j h1 h2 x).2.2⟩
  rw [Real.norm_eq_abs, ← l0P_eq hL h1 h2]
  exact hC j h1 (hr h2) x

theorem Equil.ae_eq (hS : Equil α b z l T H) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ len α) :
    l j =ᵐ[volume] lE α b z j ∧ T j =ᵐ[volume] TE α b z j ∧ H j =ᵐ[volume] (hole α b z j).fn := by
  have hL := isLen_len h0 h
  have a1 := hS.ae h0 h
  have a2 := (equil_lib h0 h b z).ae h0 h
  by_cases hN : len α = ⊤
  · have hi := (len_eq_top_iff h0 h).1 hN
    obtain ⟨-, -, -, u1, u2⟩ := irrational_solution h0 h hi
    have hr : ∀ j : ℕ, Reached α j := fun j => (reached_iff h0 h j).2 (by rw [hN]; exact le_top)
    rw [hN] at a1 a2 hL
    obtain ⟨C, hC⟩ := hS.bdd
    have e1 : ∀ j : ℕ, 1 ≤ j → l j =ᵐ[volume] lE α b z j := u1 b z C l (fun j h1 => (hS.meas j h1 (hr j)).aestronglyMeasurable)
      (fun j h1 => Eventually.of_forall fun x => by rw [← l0P_eq hL h1 le_top]; exact hC j h1 (hr j) x)
      fun j h1 => a1.nl j h1 le_top
    have hC : Plane.Competitor α ⊤ T (fun j x => T j x * (1 + Real.exp (lE α b z j x))⁻¹) (fun _ => 0) := by
      have hm : ∀ j : ℕ, BM fun x => (1 + Real.exp (lE α b z j x))⁻¹ := fun j => bm_of_mem
        ((continuous_const.add (Real.continuous_exp.comp (lE α b z j).continuous)).inv₀ fun x =>
          (add_pos one_pos (Real.exp_pos _)).ne') fun x => inv_one_add_exp _
      refine ⟨fun j h1 _ => hS.int j h1 (hr j), fun j h1 _ => mul_bdd_int (hS.int j h1 (hr j)) (hm j),
        fun j hj => absurd hj (ENat.natCast_ne_top j), fun j h1 _ => Eventually.of_forall fun x => ?_,
        fun j hj => absurd hj (ENat.natCast_ne_top j), fun j h1 _ => ?_⟩
      · have h3 := hS.nonneg j h1 (hr j) x
        have h4 := inv_one_add_exp (lE α b z j x)
        exact ⟨mul_nonneg h3 h4.1.le, mul_le_of_le_one_right h3 h4.2.le⟩
      · filter_upwards [a1.lin j h1 le_top] with x hx
        rw [hx]
        congr 1
        refine KPt_ae (fun i h3 _ => ?_) h1 le_top x
        filter_upwards [e1 i h3, a1.hole i h3 le_top] with y hy hy2
        have hd : (row α i).d ≠ 0 := (hL.d_pos i h3 (ENat.natCast_lt_top i)).ne'
        unfold Plane.holes
        rw [hy2, hy, ite_eq_right (ENat.natCast_ne_top i), add_zero, hole_ordinary z _ _ hd, div_eq_mul_inv]
    have e2 := u2 b z T _ _ hC fun j _ => Eventually.of_forall fun x => rfl
    refine ⟨e1 j h1, e2 j h1, ?_⟩
    filter_upwards [e1 j h1, e2 j h1, a1.hole j h1 le_top, a2.hole j h1 le_top] with x b1 b2 b3 b4
    rw [b3, b1, b2, b4]
  · obtain ⟨J, hJ⟩ := ENat.ne_top_iff_exists.1 hN
    rw [← hJ] at hL a1 a2 h2
    have hC := hL.complete
    have h3 : j ≤ J := by exact_mod_cast h2
    obtain ⟨b1, b2, b3⟩ := hC.unique a1 h1 h3
    obtain ⟨c1, c2, c3⟩ := hC.unique a2 h1 h3
    exact ⟨b1.trans c1.symm, b2.trans c2.symm, b3.trans c3.symm⟩

/-- The solution of the definition is the one of the library, at every point. -/
theorem Equil.eq_lib (hS : Equil α b z l T H) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ len α) :
    l j = lE α b z j ∧ T j = TE α b z j ∧ H j = (hole α b z j).fn := by
  have hL := isLen_len h0 h
  have hr := (reached_iff h0 h j).2 h2
  have a := fun x => (Eq422_iff hL h1 h2 b z l T H x).1 (hS.eq j h1 hr x)
  have b' := fun x => (Eq422_iff hL h1 h2 b z _ _ _ x).1 ((equil_lib h0 h b z).eq j h1 hr x)
  have e1 : l j = lE α b z j := funext fun x => by
    rw [(a x).1, KP_hP_ae z (L := fun j => lE α b z j) (fun i h3 h4 => (hS.ae_eq h0 h h3 h4).1) h1 h2 x]
    exact (b' x).1.symm
  have e2 : T j = TE α b z j := funext fun x => by
    rw [(a x).2.1, KPt_ae (H' := fun j => (hole α b z j).fn) (fun i h3 h4 => (hS.ae_eq h0 h h3 h4).2.2) h1 h2 x]
    exact (b' x).2.1.symm
  exact ⟨e1, e2, funext fun x => by rw [(a x).2.2, e1, e2]; exact (b' x).2.2.symm⟩

/-- **The solution at every angle**: Lemma 4.5 for rational α and 08_easyplane.tex, l. 404-445, for irrational α.  For
0 < α ≤ 1/2 and real b, z the equations (4.22) on all rows have a solution in the class of `Equil`.  It satisfies T_j > 0,
H_j > 0, and ‖T_j‖_p, ‖H_j‖_p ≤ C, ‖l_j - l⁰_j‖_p ≤ 4π sin(πα)|b|C for all j and all 1 ≤ p ≤ ∞, C = max(1, 1/(2πα)).
Two solutions in the class agree at every point of every row. -/
theorem equilibrium_solution (b z : ℝ) : ∃ l T H : ℕ → ℝ → ℝ, Equil α b z l T H ∧
    (∀ j, 1 ≤ j → Reached α j → ∀ x, 0 < T j x ∧ 0 < H j x) ∧
    (∀ p : ℝ≥0∞, 1 ≤ p → ∀ j, 1 ≤ j → Reached α j →
      eLpNorm (T j) p ≤ ENNReal.ofReal (max 1 (1/(2*π*α))) ∧ eLpNorm (H j) p ≤ ENNReal.ofReal (max 1 (1/(2*π*α))) ∧
      eLpNorm (fun x => l j x - l0P α z j) p ≤ ENNReal.ofReal (4*π*Real.sin (π*α) * |b| * max 1 (1/(2*π*α)))) ∧
    ∀ l' T' H' : ℕ → ℝ → ℝ, Equil α b z l' T' H' → ∀ j, 1 ≤ j → Reached α j → l' j = l j ∧ T' j = T j ∧ H' j = H j := by
  have hr : ∀ {j : ℕ}, Reached α j → (j:ℕ∞) ≤ len α := fun {j} hj => (reached_iff h0 h j).1 hj
  refine ⟨_, _, _, equil_lib h0 h b z, fun j h1 h2 x => pos_all h0 h b z j h1 (hr h2) x, fun p hp j h1 h2 => ⟨?_, ?_, ?_⟩,
    fun l' T' H' hS j h1 h2 => hS.eq_lib h0 h h1 (hr h2)⟩
  · exact ((tot α b z j).eLpNorm_le hp).trans (ENNReal.ofReal_le_ofReal (tot_norm h0 h b z j))
  · exact ((hole α b z j).eLpNorm_le hp).trans (ENNReal.ofReal_le_ofReal (hole_norm h0 h b z j))
  · have e : (fun x => lE α b z j x - l0P α z j) = (dev α b z j).fn := funext fun x => by
      rw [l0P_eq (isLen_len h0 h) h1 (hr h2), lE_apply, add_sub_cancel_left]
    rw [e]
    exact ((dev α b z j).eLpNorm_le hp).trans (ENNReal.ofReal_le_ofReal (dev_norm h0 h b z j))

end Equil

#print axioms kernels_4_21
#print axioms lemma_4_5
#print axioms Equil.eq_lib
#print axioms equilibrium_solution

end XXZ.AnnalsGibbs.TBA.Main
end
