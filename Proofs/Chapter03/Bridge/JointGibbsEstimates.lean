import Bridge.Rows
import AnnalsGibbs.ClaudeTBATayP7

/-!
Theorem A(i), (ii) for the joint eigenvectors of the finite chain, 0 ≤ Δ < 1.

The samples are the vectors of an orthonormal basis of joint eigenvectors of the transfer matrices in the sector N = m_L
(`Joint`; such bases exist, `exists_joint`), with Baxter polynomials of Lemma 2.1 (`Fixed`; they exist, `Joint.fixed`) and
their roots (`exists_roots`).  The law is the Gibbs law e^{-bE} of the sector, and (P1), (3.14) are the theorems of StringsIX.
Premises on the infinite chain are exponential clustering (`uniformBulk`), the identity p = P of the physical pressure and the
function of the TBA equation near z, and the boundary values (P3) of the thermal mean d_D.  At irrational angles the theorem
holds for every such basis and all such polynomials.  At rational angles (5.23) is a further premise.  It concerns the finite
chains, the basis V_L and the polynomials Q; at resonance (m ≡ 1 in (2.4)) it holds for the selection of 02_spectrum.tex:197-211,
but not for every basis with any Baxter polynomials of Lemma 2.1.
-/

set_option linter.unusedSectionVars false

set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal ComplexConjugate

namespace XXZ.AnnalsGibbs.TBA.Bridge
open Lim Seg Plane Ang Inv
open Axis (Cyl)
open scoped LogQuad
open Inversion.Reorder.Fusion.Selection (Frame Values Coeff Fixed)
open StringsIX.Resonance.Opp.General (dLimit)
open Step61.Site.Fusion.Spin.MetricForm
open StringsIX.SplitIX (interior_of_strip)
open Product.ScalarQuotient (Interior)

/-- The thermal mean d_D(ζ; b, z) of StringsIX for D = M + 2, η = it and the phase φ ∈ {0,π}, as a function of ζ = ζ' - iφ. -/
def dMean (M : ℕ) (t : ℝ) (ph : Bool) (b z : ℝ) (ζ : ℂ) : ℂ :=
  open scoped Classical in
  if h : Interior (M+1) (Line.anisotropy t) then dLimit M h b z (ζ + (Line.phase ph : ℂ) * Complex.I) else 0

/-- The parity of φ_{D_j}/π. -/
def parityD (α : ℝ) (j : ℕ) : Bool := open scoped Classical in decide (Real.cos (Ang.phD α j) < 0)

theorem phase_parity (α : ℝ) (j : ℕ) : ∃ k : ℤ, Ang.phD α j = Line.phase (parityD α j) + k * (2*π) := by
  obtain ⟨n, hn⟩ := Ang.phD_int α j
  rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
  · refine ⟨k, ?_⟩
    have h1 : Real.cos (Ang.phD α j) = 1 := by
      rw [hn, show ((2*k : ℤ) : ℝ) * π = k * (2*π) by push_cast; ring]; exact Real.cos_int_mul_two_pi k
    have h2 : parityD α j = false := by unfold parityD; rw [h1]; simp
    rw [h2, hn]
    change _ = (0:ℝ) + _
    push_cast; ring
  · refine ⟨k, ?_⟩
    have h1 : Real.cos (Ang.phD α j) = -1 := by
      rw [hn, show ((2*k+1 : ℤ) : ℝ) * π = π + k * (2*π) by push_cast; ring, Real.cos_add_int_mul_two_pi, Real.cos_pi]
    have h2 : parityD α j = true := by unfold parityD; rw [h1]; simp
    rw [h2, hn]
    change _ = π + _
    push_cast; ring

/-- The conditions on the dimension, the phase and the width in Section 3.2 hold for every row of the table. -/
theorem row_conditions {α : ℝ} (h0 : 0 < α) (h : α ≤ 1/2) {j : ℕ} (hj : 1 ≤ j) (hj2 : (j:ℕ∞) ≤ len α) :
    ∃ M, dimR α j = M+2 ∧
      (∀ k : ℕ, 0 < k → k ≤ M+1 → 0 < Real.cos (Line.phase (parityD α j)) * Real.sin (k*(π*α)) *
        Real.sin (((M+2-k:ℕ):ℝ)*(π*α))) ∧
      ∀ k : ℕ, 0 < k → k ≤ M+1 → ∀ n : ℤ, π * (row α j).c ≤ |k*(π*α)-n*π| := by
  have hA : Adm α j := (isLen_len h0 h).adm hj hj2
  have h2 : 2 ≤ dimR α j := by have := v_pos α j; have := u_pos α j hj; unfold dimR; omega
  obtain ⟨M, hM⟩ := Nat.exists_eq_add_of_le' h2
  refine ⟨M, hM, fun k hk hk2 => ?_, fun k hk hk2 n => ?_⟩
  · have h3 := (Raw.cond_easyPlane hA hj le_rfl hk (show k < (row α j).u + (row α j).v by
      change k < dimR α j; omega)).2.2
    obtain ⟨n, hn⟩ := phase_parity α j
    rw [(centre_eq α j).1, hn, Real.cos_add_int_mul_two_pi] at h3
    have h4 : ((M+2-k:ℕ):ℝ) = (((row α j).u + (row α j).v : ℕ) : ℝ) - k := by
      rw [show (row α j).u + (row α j).v = M+2 from hM, Nat.cast_sub (by omega)]
    rw [h4]
    exact h3
  · have h3 := (width hA hj le_rfl).1 k hk (by change k < dimR α j; omega) n
    rwa [mul_comm (n:ℝ) π]

/-! ### Lemma 2.1 for every joint eigenvector -/

/-- `V` is an orthonormal basis of the sector N = M of joint eigenvectors of the transfer matrices, with the eigenvalue functions
`f i` of the spectral parameter u. -/
def Joint (per : Bool) (L N : ℕ) (t b g : ℝ) (V : Frame L N) (f : Values L N) : Prop :=
  ∀ i u, (Inversion.Reorder.Fusion.Selection.transfer per L N t b g u).mulVec (V i).ofLp = f i u • (V i).ofLp

/-- Such bases exist for all lengths, sectors and real parameters. -/
theorem exists_joint (per : Bool) (L N : ℕ) (t b g : ℝ) : ∃ (V : Frame L N) (f : Values L N), Joint per L N t b g V f := by
  obtain ⟨V, f, h⟩ := Inversion.Reorder.Fusion.Selection.pointwise per L N t b g
  exact ⟨V, f, fun i u => h u i⟩

/-- Lemma 2.1 (AnnalsGibbs): every joint eigenvector has a nonzero solution Q of (eq:TQ) with Q(w̄) = conj Q(w). -/
theorem Joint.fixed {per : Bool} {L N : ℕ} {t b g : ℝ} {V : Frame L N} {f : Values L N} (h : Joint per L N t b g V f) :
    ∃ q : Coeff L N, Fixed per L N t b g V f q := by
  have h1 : ∀ i, (V i).ofLp ≠ 0 := fun i => (WithLp.ofLp_eq_zero 2).ne.mpr (V.orthonormal.ne_zero i)
  have h2 : ∀ i, ∃ c, (Inversion.Reorder.Fusion.Selection.equation per L N t b g (f i)).RealSolution c := by
    intro i
    cases per
    · exact Q.Generic.ABA.Open.physical_open (List.nodup_finRange L) (fun j => List.mem_finRange j) t b g (h1 i) (h i)
    · exact Q.Generic.ABA.physical_periodic (List.nodup_reverse.mpr (List.nodup_finRange L))
        (by simp) t b (h1 i) (h i)
  choose q hq using h2
  exact ⟨q, fun i => ⟨h i, hq i⟩⟩

section Row
variable {m : ℕ → ℕ} [∀ L, Nonempty (Sector L (m L))] {V : ∀ L, Frame L (m L)} {f : Inversion.Reorder.Fusion.Ends.Values m}
  {q : ∀ L, Coeff L (m L)} {per : Bool} {b z ν α a g : ℝ}

/-- The premises (P1), (P2) of Section 3.2 for the row j: they hold for the Gibbs law of the joint eigenvectors in the sectors
N = m_L with m_L/L → ν if the chain is clustering near z and the physical pressure has the derivative ν - 1/2 at z; the function
d_D is the thermal mean `dMean`.  (P3) is left as a premise. -/
theorem secEst_row (h0 : 0 < α) (h1 : α ≤ 1/2) {j : ℕ} (hj : 1 ≤ j) (hj2 : (j:ℕ∞) ≤ len α)
    (h : ∀ L, Fixed per L (m L) (π*α) a g (V L) (f L) (q L)) (hm : ∀ L, m L ≤ L)
    (hu : StringsIX.Resonance.Model.uniformBulk b z (Real.cos (π*α))) (hν : 0 < ν) (hν' : ν < 1)
    (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν)) (hz : HasDerivAt (Gibbs.Bond.pressure b (Real.cos (π*α))) (ν-1/2) z)
    {F : ℝ → ℝ} (h3 : ∀ x : ℝ, x ≠ 0 → (dMean (dimR α j - 2) (π*α) (parityD α j) b z x).im = π * F x) :
    SecEst (gibbs per (π*α) a g V b) (π*α) (Ang.phD α j) (π * (row α j).c) {0}
      (fun L => (ends per a g).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L)
      (fun L i => fusedT (ends per a g) Complex.sinh Complex.cosh (π*α) L (f L i)) (fun L => (ends per a g).r * L) (dimR α j)
      F (dMean (dimR α j - 2) (π*α) (parityD α j) b z) := by
  obtain ⟨M, hM, hp, hd⟩ := row_conditions h0 h1 hj hj2
  obtain ⟨k, hk⟩ := phase_parity α j
  have ht : 0 ≤ π*α := by positivity
  have hQ : ∀ L i, Bax.Solves (ends per a g) Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L (f L i) (q L i) :=
    fun L i => fixed_solves (h L) i
  have e1 : dMean (dimR α j - 2) (π*α) (parityD α j) b z =
      fun ζ => dLimit M (interior_of_strip hp) b z (ζ + (Line.phase (parityD α j) : ℂ) * Complex.I) := by
    funext ζ
    unfold dMean
    rw [hM, Nat.add_sub_cancel]
    exact dite_eq_left (interior_of_strip hp)
  obtain ⟨p2, p3⟩ := estDer_phase ht h hm hp hd hu hν hν' hn hz
  refine ⟨?_, ?_, ?_, fun x hx => h3 x hx⟩
  · rw [hM]
    exact Bax.estP_phase _ hQ hk (estP_phase b ht h hm (Gibbs.Bond.interior_of_limit hν hν' hn) hp hd)
  · rw [e1]; exact p2
  · rw [e1, hM]
    exact Bax.estDer_phase _ hQ hk p3
/-- The roots of the Baxter polynomials, with the losses of degree at the two ends. -/
theorem exists_roots (h : ∀ L, Fixed per L (m L) (π*α) a g (V L) (f L) (q L)) :
    ∃ r : ∀ L (_ : Sector L (m L)), Fin ((ends per a g).r * m L) → ℂ ⊕ Bool, ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w,
      Bax.poly Complex.sinh Complex.cosh (q L i) (ends per a g) w = C * Qplane (r L i) w := by
  choose r hr using fun L i => Bax.roots_plane (ends per a g) (fixed_solves (h L) i).ne
  exact ⟨r, hr⟩

theorem number_const (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν)) (P : ∀ L, Measure (Sector L (m L))) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun L => P L {_i | ε ≤ |(m L : ℝ) / L - ν|}) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Metric.tendsto_nhds.1 hn ε hε] with L hL
  rw [Real.dist_eq] at hL
  have : {_i : Sector L (m L) | ε ≤ |(m L : ℝ) / L - ν|} = ∅ := by
    ext i
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
    exact hL
  rw [this, measure_empty]

variable (h0 : 0 < α) (h1 : α ≤ 1/2) (hF : ∀ L, Fixed per L (m L) (π*α) a g (V L) (f L) (q L)) (hm : ∀ L, m L ≤ L)
  (hν : 0 < ν) (hν' : ν < 1) (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
  (hz : HasDerivAt (Gibbs.Bond.pressure b (Real.cos (π*α))) (ν-1/2) z)
  (hu : StringsIX.Resonance.Model.uniformBulk b z (Real.cos (π*α)))
  (hP : ∀ᶠ y in 𝓝 z, Gibbs.Bond.pressure b (Real.cos (π*α)) y = Pr α b y)
  (r : ∀ L (_ : Sector L (m L)), Fin ((ends per a g).r * m L) → ℂ ⊕ Bool)
  (hr : ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, Bax.poly Complex.sinh Complex.cosh (q L i) (ends per a g) w = C * Qplane (r L i) w)
include h0 h1 hF hm hν hν' hn hz hu hP hr

/-- **Theorem A(i), (ii) for the finite chain at irrational angles, Δ = cos πα, 0 < α < 1/2.**  Let V_L be an orthonormal basis
of joint eigenvectors of the transfer matrices in the sector N = m_L (periodic with a twist, or open with two end fields), with
Baxter polynomials as in Lemma 2.1; let m_L/L → ν ∈ (0,1), and let the physical pressure p satisfy p_z(b,z) = ν - 1/2, z ≤ 0.
Assume for the infinite chain (1) clustering near z, (2) p(b,·) = P(b,·) near z, (3) Im d_D(x) = πf_D(x), x ≠ 0, for the
thermal means of all rows.  Then for the Gibbs law e^{-bE} on the eigenvectors the measures of the roots converge weakly in
probability to the string measure (1.6), of mass ν and without mass at the ends, and the roots form strings as in Theorem A(ii).
-/
theorem chain_irrational (hi : Irrational α) (hz0 : z ≤ 0)
    (h3 : ∀ j : ℕ, 1 ≤ j → ∀ x : ℝ, x ≠ 0 → (dMean (dimR α j - 2) (π*α) (parityD α j) b z x).im =
      π * fDf α (fun i => (hole α b z i).fn) j x) :
    (HasSum (fun j => ((row α (j+1)).u : ℝ) * ∫ x, rhoE ⊤ α b z (j+1) x) ν ∧
    (∀ i : Bool, ((Plane.target α ⊤ (rhoE ⊤ α b z) (tauE ⊤ α b z)).map fun p => (Sum.inl (p.2, p.1) : Cyl)) {Sum.inr i} = 0) ∧
    ((Plane.target α ⊤ (rhoE ⊤ α b z) (tauE ⊤ α b z)).map fun p => (Sum.inl (p.2, p.1) : Cyl)).real univ = ν ∧
    ∀ (φ : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => gibbs per (π*α) a g V b L
      {i | ε ≤ |∫ q, φ (zeta q) ∂(rootM ((ends per a g).r * L) (cylP ∘ r L i)) -
        ∫ q, φ (zeta q) ∂((Plane.target α ⊤ (rhoE ⊤ α b z) (tauE ⊤ α b z)).map fun p => (Sum.inl (p.2, p.1) : Cyl))|})
          atTop (𝓝 0)) ∧
    Asg.Assigned (gibbs per (π*α) a g V b) (ends per a g).r volume (fun i : Sp ⊤ => i.1.len α)
      (fun i k => ((angle α i.1 k : ℝ) : Circ)) (fun i => spd (rhoE ⊤ α b z) (tauE ⊤ α b z) i.1) (Asg.halfR (ends per a g))
      fun L ω i => Asg.posP (r L ω i) := by
  have hlen : len α = ⊤ := (len_eq_top_iff h0 h1).2 hi
  have hd : HasDerivAt (fun z => Pr α b z) (ν - 1/2) z := hz.congr_of_eventuallyEq (hP.mono fun y hy => hy.symm)
  exact Bax.thmA_irrational (M := fun L _ => m L) (gibbs per (π*α) a g V b) h0 h1 hi hz0 hd (ends_unit per a g)
    (fun L i => fixed_solves (hF L) i) (fun ε hε => number_const hn _ ε hε)
    (fun j hj => secEst_row h0 h1 hj (by rw [hlen]; exact le_top) hF hm hu hν hν' hn hz (h3 j hj)) r hr

/-- **Theorem A(i), (ii) for the finite chain at rational angles 0 < α ≤ 1/2**: as `chain_irrational`, for the J rows of the table
and both species of the last row.  Additional premise: (5.23) for the Baxter polynomials at the terminal edge, with 𝒫 of (5.21),
(5.24), where I_s has the data (3.16) (`DataRow`).  (5.23) is a condition on V_L and Q, which Lemma 2.1 does not determine at
resonance (02_spectrum.tex:197-211, 245-266). -/
theorem chain_rational {J : ℕ} (hJ : Complete α J)
    (h3 : ∀ j : ℕ, 1 ≤ j → j ≤ J → ∀ x : ℝ, x ≠ 0 → (dMean (dimR α j - 2) (π*α) (parityD α j) b z x).im =
      π * fDf α (fun i => (hole α b z i).fn) j x)
    {Is : ℝ → ℝ → ℝ} (hIs : DataRow α b z J Is)
    (h523 : LimitDp α (π * (row α J).c)
      (calP ((row α J).u + (row α J).v : ℕ) Is fun x => TE α b z J x - rhoE J α b z J x - tauE J α b z x)
      (gibbs per (π*α) a g V b) (fun L => (((ends per a g).r * L : ℕ) : ℝ)) fun L ω => Qplane (r L ω)) :
    ((∑ j ∈ Finset.range J, ((row α (j+1)).u : ℝ) * ∫ x, rhoE J α b z (j+1) x) + ((row α J).v : ℝ) * ∫ x, tauE J α b z x = ν ∧
    (∀ i : Bool, ((Plane.target α J (rhoE J α b z) (tauE J α b z)).map fun p => (Sum.inl (p.2, p.1) : Cyl)) {Sum.inr i} = 0) ∧
    ((Plane.target α J (rhoE J α b z) (tauE J α b z)).map fun p => (Sum.inl (p.2, p.1) : Cyl)).real univ = ν ∧
    ∀ (φ : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => gibbs per (π*α) a g V b L
      {i | ε ≤ |∫ q, φ (zeta q) ∂(rootM ((ends per a g).r * L) (cylP ∘ r L i)) -
        ∫ q, φ (zeta q) ∂((Plane.target α J (rhoE J α b z) (tauE J α b z)).map fun p => (Sum.inl (p.2, p.1) : Cyl))|})
          atTop (𝓝 0)) ∧
    Asg.Assigned (gibbs per (π*α) a g V b) (ends per a g).r volume (fun i : Sp J => i.1.len α)
      (fun i k => ((angle α i.1 k : ℝ) : Circ)) (fun i => spd (rhoE J α b z) (tauE J α b z) i.1) (Asg.halfR (ends per a g))
      fun L ω i => Asg.posP (r L ω i) := by
  have hlen : len α = J := (Complete.isLen hJ).eq_len.symm
  have hd : HasDerivAt (fun z => Pr α b z) (ν - 1/2) z := hz.congr_of_eventuallyEq (hP.mono fun y hy => hy.symm)
  exact Bax.thmA_rational (M := fun L _ => m L) (gibbs per (π*α) a g V b) hJ hd (ends_unit per a g)
    (fun L i => fixed_solves (hF L) i) (fun ε hε => number_const hn _ ε hε)
    (fun j hj hj2 => secEst_row h0 h1 hj (by rw [hlen]; exact_mod_cast hj2) hF hm hu hν hν' hn hz (h3 j hj hj2)) r hr hIs h523
end Row

#print axioms exists_joint
#print axioms Joint.fixed
#print axioms secEst_row
#print axioms exists_roots
#print axioms chain_irrational
#print axioms chain_rational
end XXZ.AnnalsGibbs.TBA.Bridge
end
