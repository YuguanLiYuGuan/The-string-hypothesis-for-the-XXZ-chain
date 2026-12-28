import AnnalsGibbs.ClaudeTBASplitC
import AnnalsGibbs.ClaudeTBAThmR
import AnnalsGibbs.ClaudeTBAPlaneX

/-!
(3.15) and Theorem A(i) for 0 ≤ Δ < 1, from the two estimates of Section 3.2 and the boundary values (4.28).

Let 0 < α ≤ 1/2, Δ = cos πα.  For every row j ≥ 1 of the table of Section 4.3, D = D_j = u_j + v_j, the premises are (P1),
Proposition 3.2 as convergence p_D → 1 in probability on compact subsets of the strip |y| < πc_j without the line x = 0, (P2),
the estimate before (3.14) with a function d_D holomorphic on this set, and (P3), Im d_D(x) = πf_D(x) for x ≠ 0, where
πX_D = πf_D + ∂_yH_D^edge is the function of (4.28) (`SecEst`).  The roots are invariant under conjugation, the fields are real
and |𝔱| = 1.  The functions F_ij are holomorphic for Re w ≠ 0 and given there by the sums (2.8) (`HolExt`).

`limitABp_of_est` gives (3.15) at the lengths D_j of all rows, and `thmA_irrational_of_est`, `thmA_rational_of_est` give Theorem
A(i) without the premise (3.15); at rational angles (5.23) remains a premise.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology Real ENNReal ComplexConjugate

namespace XXZ.AnnalsGibbs.TBA.Inv
open Axis Lim Seg Plane InnerProductSpace Smooth Har Ang
open scoped LogQuad

variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L))
  [∀ L, IsProbabilityMeasure (P L)] {α : ℝ} {Λ : ℕ∞}

/-- The dimension D_j = u_j + v_j of the row j. -/
def dimR (α : ℝ) (j : ℕ) : ℕ := (row α j).u + (row α j).v

/-- The point wP α j p of `LimitABp` is the point w = ζ + iφ_D - Dη of 04_inversion.tex:11-15, D = D_j. -/
theorem shiftD_wP (α : ℝ) (j : ℕ) (p : ℝ × ℝ) : shiftD (π*α) (Ang.phD α j) (dimR α j) (wL p) = wP α j p := by
  unfold shiftD wP wL dimR
  push_cast
  ring

/-- u_0 has no zeros in the strip |y| < πc_j of the row j. -/
theorem sinh_row (hL : IsLen α Λ) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ Λ) {ζ : ℂ} (hζ : ζ ∈ Smooth.strip (π * (row α j).c)) :
    Complex.sinh (shiftD (π*α) (Ang.phD α j) (dimR α j) ζ / 2) ≠ 0 := by
  obtain ⟨c0, d0, hA, A1⟩ := row_data hL h1 h2
  obtain ⟨m, hm⟩ := phD_int α j
  intro h0
  have h3 : Complex.sin (shiftD (π*α) (Ang.phD α j) (dimR α j) ζ / 2 * Complex.I) = 0 := by rw [Complex.sin_mul_I, h0, zero_mul]
  obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.1 h3
  have h4 := congrArg Complex.re hk
  have h5 : (shiftD (π*α) (Ang.phD α j) (dimR α j) ζ / 2 * Complex.I).re = -(ζ.im + (Ang.phD α j - dimR α j * (π*α))) / 2 := by
    rw [Complex.mul_I_re, show (2:ℂ) = ((2:ℝ):ℂ) by push_cast; rfl, Complex.div_ofReal_im, shiftD_im]; ring
  have h6 : ((k:ℂ) * π).re = k * π := by simp
  rw [h5, h6] at h4
  have h7 : ((dimR α j : ℕ) : ℝ) * (π * α) = π * (1 - (row α j).σ * (row α j).d) - m * π := by
    rw [← hm]; unfold Ang.phD dimR; push_cast; ring
  rw [h7, hm] at h4
  have h8 : |ζ.im| < π * (row α j).c := hζ
  have h9 : |ζ.im + (row α j).σ * (π * (row α j).d)| < π := by
    have a1 : |(row α j).σ * (π * (row α j).d)| = π * (row α j).d := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg Real.pi_pos.le d0)]
      rcases mul_self_eq_one_iff.1 (sg_sq α j) with h | h <;> rw [h] <;> simp
    calc _ ≤ |ζ.im| + |(row α j).σ * (π * (row α j).d)| := abs_add_le _ _
      _ < π * (row α j).c + π * (row α j).d := by rw [a1]; linarith
      _ = π * (row α j).A := by rw [hA]; ring
      _ < π := by nlinarith [Real.pi_pos]
  have h10 : ζ.im + (row α j).σ * (π * (row α j).d) = ((1 - 2*m - 2*k : ℤ) : ℝ) * π := by push_cast; linarith
  rw [h10, abs_mul, abs_of_pos Real.pi_pos] at h9
  have h11 : |((1 - 2*m - 2*k : ℤ) : ℝ)| < 1 := by
    by_contra h12
    nlinarith [Real.pi_pos, not_lt.1 h12]
  rw [← Int.cast_abs] at h11
  have h12 : |1 - 2*m - 2*k| < 1 := by exact_mod_cast h11
  rw [Int.abs_lt_one_iff] at h12
  omega

/-- **(3.15) for 0 ≤ Δ < 1, from (P1), (P2) and (P3).**  Let 0 < α ≤ 1/2, Δ = cos πα, and let the premises hold for the lengths
D_j of all rows of the table, on the strips |y| < πc_j without the line x = 0.  Let I_{D_j} be the functions of (3.16), (4.28) for
the solution of (4.22) at (b,z).  Then the normalized logarithms of F_{0D} and F_{1,D+1} converge in measure to H_0 + I_D and
H_D - I_D for every D = D_j. -/
theorem limitABp_of_est (hL : IsLen α Λ) (b z : ℝ) (e : Ends) (he : UnitTwist e) {n : ∀ L, Ω L → ℕ}
    (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cylP (r L ω (σ i)) = reflCyl (cylP (r L ω i)))
    {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ}
    (hF : ∀ L ω, HolExt (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α) {0} (F L ω))
    {d : ℕ → ℂ → ℂ} (h34 : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ Λ → SecEst P (π*α) (Ang.phD α j) (π * (row α j).c) {0}
      (fun L => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F (fun L => e.r * L) (dimR α j)
      (fDf α (fun i => (hole α b z i).fn) j) (d j))
    {I : ℕ → ℝ → ℝ → ℝ} (hI : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ Λ → DataRow α b z j (I j)) :
    LimitABp Λ α I P (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω =>
      fused (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α) := by
  intro j h1 h2 K hK hKt δ hδ
  obtain ⟨c0, d0, hA, A1⟩ := row_data hL h1 h2
  obtain ⟨m, hm⟩ := phD_int α j
  have hT : 0 < π * (row α j).c := mul_pos Real.pi_pos c0
  have hadm := hL.adm h1 h2
  have hD : 0 < dimR α j := Nat.add_pos_left (u_pos α j h1) _
  have hG : ∀ L ω, MidGeo Complex.sinh Complex.cosh (π*α) (Ang.phD α j) ((-1)^m) {0} (Qplane (r L ω)) := fun L ω => by
    rw [hm]; exact geo_plane (π*α) m (hr L ω)
  have hS := h34 j h1 h2
  have hJ := hI j h1 h2
  have key := limit_row (P := P) (d := d j) Complex.differentiable_sinh Complex.differentiable_cosh e he hT hG hF hD hS.hol
    (fun ζ hζ => sinh_row hL h1 h2 hζ) hS.p1 hS.p2 (I := fun w => I j w.re w.im) (hJ.harm.mono (offLines_sub _ _))
    (fun x _ => by simpa using hJ.zero x)
    (e' := fun x => π * ((row α j).σ * KK (row α j).d x))
    (fun x _ => by
      refine (edge_kernel hadm h1 le_rfl x).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
      beta_reduce
      rw [← shiftD_wP]
      rfl)
    (fun x hx => by
      have h3 := hJ.normal x
      rw [hS.p3 x hx]
      have h4 : (fun y : ℝ => I j ((x:ℂ) + y * Complex.I).re ((x:ℂ) + y * Complex.I).im) = I j x := by
        funext y; simp
      rw [h4]
      refine h3.congr_deriv ?_
      unfold XDf
      ring)
  -- the domain
  let V : Set (ℝ × ℝ) := {p | |p.2| < π * (row α j).c ∧ p.1 ∉ ({0} : Set ℝ)}
  have hVo : IsOpen V := (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).inter
    (isClosed_singleton.isOpen_compl.preimage continuous_fst)
  have hKV : volume (K \ V) = 0 := by
    refine measure_mono_null (t := ({0} : Set ℝ) ×ˢ univ) (fun p hp => ⟨?_, mem_univ _⟩) ?_
    · by_contra h3; exact hp.2 ⟨hKt p hp.1, h3⟩
    · rw [Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, zero_mul]
  have hW : Continuous fun p : ℝ × ℝ => wP α j p := by unfold wP; fun_prop
  have Winj : Function.Injective fun p : ℝ × ℝ => wP α j p := fun p q hpq => by
    have a1 := congrArg Complex.re hpq
    have a2 := congrArg Complex.im hpq
    beta_reduce at a1 a2
    rw [wP_re, wP_re] at a1
    rw [wP_im, wP_im] at a2
    exact Prod.ext a1 (by linarith)
  have hwc : Continuous wL := by unfold wL; fun_prop
  refine area_small hVo.measurableSet hK hKV
    (S' := fun L ω => {p | ¬ ((F L ω 0 (dimR α j) (wP α j p) ≠ 0 ∧
      |lg ((e.r * L : ℕ) : ℝ) (F L ω 0 (dimR α j) (wP α j p)) - (edgeH α 0 (wP α j p) + I j p.1 p.2)| < δ) ∧
      (F L ω 1 (dimR α j + 1) (wP α j p) ≠ 0 ∧
      |lg ((e.r * L : ℕ) : ℝ) (F L ω 1 (dimR α j + 1) (wP α j p)) - (edgeH α (dimR α j) (wP α j p) - I j p.1 p.2)| < δ))})
    (fun L ω => ?_) fun K' hK' hKV' => ?_
  · have a1 := ((countable_verts (hG L ω).zeros (π*α)).preimage Winj).measure_zero (volume : Measure (ℝ × ℝ))
    have a2 : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)), p ∉ K \ V := measure_eq_zero_iff_ae_notMem.1 hKV
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 a1, a2] with p hp hp2 hp3
    refine ⟨hp3.1, ?_⟩
    have hpV : p ∈ V := by by_contra h6; exact hp2 ⟨hp3.1, h6⟩
    have hre : (wP α j p).re ∉ ({0} : Set ℝ) := by rw [wP_re]; exact hpV.2
    have e1 := (hF L ω).eq 0 (dimR α j) hD (wP α j p) hre (not_not.1 hp)
    have e2 := (hF L ω).eq 1 (dimR α j + 1) (by omega) (wP α j p) hre (not_not.1 hp)
    have h7 := hp3.2
    rw [e1, e2]
    exact h7
  · have a1 := key (wL '' K') (hK'.image hwc) (by
      rintro _ ⟨p, hp, rfl⟩
      have h3 := (hKV' hp).2
      exact ⟨by simpa [wL] using h3.1, by simpa [wL] using h3.2⟩) δ hδ
    refine prob_mono a1 (Eventually.of_forall fun L ω hω h3 => ?_)
    obtain ⟨p, hp, h4⟩ := hω
    refine h4 ?_
    have h5 := h3 (wL p) (mem_image_of_mem _ hp)
    rw [shiftD_wP] at h5
    have r1 : (wL p).re = p.1 := by simp [wL]
    have r2 : (wL p).im = p.2 := by simp [wL]
    have r3 : Real.log ‖Complex.sinh (wP α j p / 2)‖ = edgeH α 0 (wP α j p) := by
      unfold edgeH; rw [Nat.cast_zero, zero_mul, add_zero]
    rw [r1, r2, r3] at h5
    exact h5

/-! ### Theorem A(i) -/

/-- **Theorem A(i) at irrational angles, from the estimates of Section 3.2.**  Let 0 < α ≤ 1/2 be irrational, Δ = cos πα.  Let
z ≤ 0 satisfy P_z(b,z) = ν - 1/2, and let ρ_j be the equilibrium densities of (4.22) at (b,z).  Let the rM roots, on the cylinder
with its two ends, be invariant under conjugation, let their number divided by rL converge to ν in probability, and let the fields
be real, |𝔱| = 1.  Let F_ij be the fused eigenvalues, holomorphic for Re w ≠ 0 and given by the sums (2.8), and let (P1), (P2),
(P3) hold for the lengths D_j of all rows, on the strips |y| < πc_j without the line x = 0: p_D → 1 in probability,
E_L|p_D((B'/B - A'/A)/(2rL) - d_D)| → 0, and Im d_D(x) = πf_D(x) for x ≠ 0 with f_D from (4.28).  Then Σ_j u_j ∫ρ_j = ν, and in
probability μ_L = (rL)⁻¹ Σ_i δ_{w_i} converges weakly on the cylinder with its two ends to
Σ_j Σ_{k=1}^{u_j} (x ↦ x + iθ_{j,k})_*(ρ_j dx) with the angles θ_{j,k} = -π(1-σ_jA_j) + (2k-1)πα of Definition 1.1; no mass
escapes to the ends. -/
theorem thmA_irrational_of_est (h0 : 0 < α) (h : α ≤ 1/2) (hi : Irrational α) {b z ν : ℝ} (hz : z ≤ 0)
    (hd : HasDerivAt (fun z => Pr α b z) (ν - 1/2) z) (e : Ends) (he : UnitTwist e)
    {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cylP (r L ω (σ i)) = reflCyl (cylP (r L ω i)))
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ}
    (hF : ∀ L ω, HolExt (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α) {0} (F L ω))
    {d : ℕ → ℂ → ℂ} (h34 : ∀ j : ℕ, 1 ≤ j → SecEst P (π*α) (Ang.phD α j) (π * (row α j).c) {0}
      (fun L => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F (fun L => e.r * L) (dimR α j)
      (fDf α (fun i => (hole α b z i).fn) j) (d j)) :
    HasSum (fun j => ((row α (j+1)).u : ℝ) * ∫ x, rhoE ⊤ α b z (j+1) x) ν ∧
    (∀ i : Bool, ((Plane.target α ⊤ (rhoE ⊤ α b z) (tauE ⊤ α b z)).map fun p => (Sum.inl (p.2, p.1) : Cyl)) {Sum.inr i} = 0) ∧
    ((Plane.target α ⊤ (rhoE ⊤ α b z) (tauE ⊤ α b z)).map fun p => (Sum.inl (p.2, p.1) : Cyl)).real univ = ν ∧
    ∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |∫ q, f (zeta q) ∂(rootM (e.r * L) (cylP ∘ r L ω)) -
      ∫ q, f (zeta q) ∂((Plane.target α ⊤ (rhoE ⊤ α b z) (tauE ⊤ α b z)).map fun p => (Sum.inl (p.2, p.1) : Cyl))|})
        atTop (𝓝 0) := by
  have hL := inf_of_irrational h0 h hi
  have hI := fun (j : ℕ) (h1 : 1 ≤ j) => exists_I hL b z h1 le_top
  exact thmA_irrational P h0 h hi hz hd (fun j h1 => (hI j h1).1) (fun j h1 => (hI j h1).2.1) (fun j h1 => (hI j h1).2.2) e r hr
    hν
    (limitABp_of_est P hL b z e he r hr hF (fun j h1 _ => h34 j h1) fun j h1 _ => ⟨(hI j h1).1, (hI j h1).2.1, (hI j h1).2.2⟩)

/-- **Theorem A(i) at rational angles, from the estimates of Section 3.2 and (5.23).**  Let 0 < α ≤ 1/2 be rational, Δ = cos πα;
the table of Section 4.3 has J rows, the last with two species, and α = p/s, s = u_J + v_J.  Let z satisfy P_z(b,z) = ν - 1/2, and
let ρ_j, ρ_- be the equilibrium densities of (4.22) at (b,z).  Let the premises on the roots, their number and the functions F_ij
be those of `thmA_irrational_of_est`, let (P1), (P2), (P3) hold for the lengths D_j of the J rows, and let (5.23) hold with 𝒫
given by (5.21) and (5.24), where I_s = I_{D_J} is the function with the data (3.16), (4.28).  Then
Σ_j u_j ∫ρ_j + v_J ∫ρ_- = ν, and in probability μ_L = (rL)⁻¹ Σ_i δ_{w_i} converges weakly on the cylinder with its two ends to the
measure of the strings of Definition 1.1, both terminal species included; no mass escapes to the ends. -/
theorem thmA_rational_of_est {J : ℕ} (hJ : Complete α J) {b z ν : ℝ} (hd : HasDerivAt (fun z => Pr α b z) (ν - 1/2) z)
    (e : Ends) (he : UnitTwist e) {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cylP (r L ω (σ i)) = reflCyl (cylP (r L ω i)))
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ}
    (hF : ∀ L ω, HolExt (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α) {0} (F L ω))
    {d : ℕ → ℂ → ℂ} (h34 : ∀ j : ℕ, 1 ≤ j → j ≤ J → SecEst P (π*α) (Ang.phD α j) (π * (row α j).c) {0}
      (fun L => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F (fun L => e.r * L) (dimR α j)
      (fDf α (fun i => (hole α b z i).fn) j) (d j))
    {Is : ℝ → ℝ → ℝ} (hIs : DataRow α b z J Is)
    (h523 : LimitDp α (π * (row α J).c)
      (calP ((row α J).u + (row α J).v : ℕ) Is fun x => TE α b z J x - rhoE J α b z J x - tauE J α b z x) P
      (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω => Qplane (r L ω)) :
    (∑ j ∈ Finset.range J, ((row α (j+1)).u : ℝ) * ∫ x, rhoE J α b z (j+1) x) + ((row α J).v : ℝ) * ∫ x, tauE J α b z x = ν ∧
    (∀ i : Bool, ((Plane.target α J (rhoE J α b z) (tauE J α b z)).map fun p => (Sum.inl (p.2, p.1) : Cyl)) {Sum.inr i} = 0) ∧
    ((Plane.target α J (rhoE J α b z) (tauE J α b z)).map fun p => (Sum.inl (p.2, p.1) : Cyl)).real univ = ν ∧
    ∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |∫ q, f (zeta q) ∂(rootM (e.r * L) (cylP ∘ r L ω)) -
      ∫ q, f (zeta q) ∂((Plane.target α J (rhoE J α b z) (tauE J α b z)).map fun p => (Sum.inl (p.2, p.1) : Cyl))|})
        atTop (𝓝 0) := by
  have hL := hJ.isLen
  let I : ℕ → ℝ → ℝ → ℝ := fun j => if j = J then Is else JD α (hE (J:ℕ∞) α b z) j
  have IJ : I J = Is := ite_eq_left rfl
  have hI : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ (J:ℕ∞) → DataRow α b z j (I j) := fun j h1 h2 => by
    by_cases hj : j = J
    · subst hj
      rw [IJ]; exact hIs
    · have h3 := exists_I hL b z h1 h2
      rw [show I j = JD α (hE (J:ℕ∞) α b z) j from ite_eq_right hj]
      exact ⟨h3.1, h3.2.1, h3.2.2⟩
  exact thmA_rational P hJ hd (fun j h1 h2 => (hI j h1 h2).harm) (fun j h1 h2 => (hI j h1 h2).zero)
    (fun j h1 h2 => (hI j h1 h2).normal) e r hr hν
    (limitABp_of_est P hL b z e he r hr hF (fun j h1 h2 => h34 j h1 (by exact_mod_cast h2)) hI) (by rw [IJ]; exact h523)

#print axioms limitABp_of_est
#print axioms thmA_irrational_of_est
#print axioms thmA_rational_of_est
end XXZ.AnnalsGibbs.TBA.Inv
end
