import AnnalsGibbs.ClaudeTBATayP4
import AnnalsGibbs.ClaudeTBAPlaneX
import AnnalsGibbs.ClaudeTBALimRes
import AnnalsGibbs.ClaudeTBAMomEx

/-!
The two identities of (4.28) from the finite chain (08_easyplane.tex:156-170, 317-333, 464-466; 04_inversion.tex:284-298 and
362-376).

For a row k and real x let d(x; b) = d_{D_k}(x; b, z) be the logarithmic derivative (3.12) on the midline, and let I(x,y) be
harmonic for |y| < πc_k with I(x,0) = 0 and the normal derivative (3.16) at y = 0, that is Im d(x; b) + ∂_y H^{edge}_{D_k}(x,0).
At a rational angle let d be real analytic in b with the second line of (3.19).  Then d = iπ f_{D_k}, and I has the normal
derivative π X_{D_k}, so that ∂_y I = π C_{y/π} X_{D_k} in the strip.  At an irrational angle the first identity follows by
continuity of d in the angle, and the second one from the first by (3.16) at this angle.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real Classical

namespace XXZ.AnnalsGibbs.TBA.Plane
open Src Smooth Taylor

/-! ### The inputs -/

/-- The finite-chain input for the function d(b) = d_{D_k}(x₀; b, z) at a rational angle α: d is real analytic in b, and for every
n ≥ 0 there are fused transfer eigenvalues of one pair of dimension D_k centred at x₀ + iφ_{D_k} and of n temperature pairs, with
the properties `FusionP`, for which the second line of (3.19) holds: ∂_{β_1} ⋯ ∂_{β_n} ∂_λ log Λ at zero displacements is the n-th
derivative of d at b = 0.  Here J is the number of rows of the table of α and p the numerator of α. -/
structure RespPlane (α z : ℝ) (k : ℕ) (x₀ : ℝ) (d : ℝ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℝ d univ
  coeff : ∀ J p : ℕ, Complete α J → dimD α J * α = p → ∀ n, ∃ (U : Set (Fin (n+1) → ℂ)) (T Tr : ℕ → (Fin (n+1) → ℂ) → ℂ → ℂ),
    FusionP α J p z (Fin.cons k fun _ => 1) (Fin.cons x₀ fun _ => 0) U T Tr ∧
      mixed (n+1) (fun w : Fin (n+1) → ℂ => Complex.log (LamP α (Fin.cons k fun _ => 1) (Fin.cons x₀ fun _ => 0) Tr
        (Fin.cons (w 0) fun i => 2 * Complex.I * Real.sin (π * α) * w i.succ))) = iteratedDeriv n d 0

/-- The input at an irrational angle α, for d_{D_k}(x₀; b, z) as a function d(a, b) of the angle a and of b: the input `RespPlane`
at the rational angles a whose table has at least k rows, and continuity of d in the angle at α for the given b, as stated after
(3.12). -/
structure RespAngle (α b z : ℝ) (k : ℕ) (x₀ : ℝ) (d : ℝ → ℝ → ℂ) : Prop where
  rational : ∀ a, 0 < a → a ≤ 1/2 → ¬ Irrational a → (k:ℕ∞) ≤ len a → RespPlane a z k x₀ (d a)
  cont : ContinuousWithinAt (fun a => d a b) (Ioc 0 (1/2)) α

/-- The data (3.16) for the row k and the function d(x) = d_{D_k}(x; b, z) on the midline: I(x,y) is harmonic for |y| < πc_k, zero
for y = 0, and has there the normal derivative Im d(x) + ∂_y H^{edge}_{D_k}(x,0).  Only the points x ≠ 0 are used, since the
estimates of Section 3.2 exclude the line x = 0; the value at x = 0 follows by continuity (`normal_of_ne`). -/
structure NormalData (α : ℝ) (k : ℕ) (d : ℝ → ℂ) (I : ℝ → ℝ → ℝ) : Prop where
  harm : InnerProductSpace.HarmonicOnNhd (fun w : ℂ => I w.re w.im) {w | |w.im| < π * (row α k).c}
  zero : ∀ x, I x 0 = 0
  normal : ∀ x, x ≠ 0 → HasDerivAt (I x)
    ((d x).im + deriv (fun y => Ang.edgeH α ((row α k).u + (row α k).v) (Ang.wP α k (x, y))) 0) 0

/-! ### The first identity -/

/-- The table of a rational angle is complete, and the dimension of its last row is a multiple of the denominator: D_J α is a
natural number p. -/
theorem exists_numerator {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2) (hq : ¬ Irrational α) :
    ∃ J p : ℕ, Complete α J ∧ dimD α J * α = p := by
  obtain ⟨J, hC⟩ := exists_complete' h0 h1 hq
  obtain ⟨-, q, h2, -⟩ := hC.rational
  have hD : (0:ℝ) < ((row α J).u + (row α J).v : ℕ) := by
    have := v_pos α J
    exact_mod_cast (by omega : 0 < (row α J).u + (row α J).v)
  have hq0 : 0 ≤ q := by
    by_contra h3
    have h4 : (q:ℝ) < 0 := by exact_mod_cast not_le.1 h3
    rw [h2] at h0
    exact absurd h0 (not_lt.2 (div_nonpos_of_nonpos_of_nonneg h4.le hD.le))
  refine ⟨J, q.toNat, hC, ?_⟩
  have h3 : ((q.toNat : ℕ) : ℝ) = (q : ℝ) := by exact_mod_cast congrArg (fun n : ℤ => (n : ℝ)) (Int.toNat_of_nonneg hq0)
  rw [h3]
  unfold dimD
  have h4 : α * ((row α J).u + (row α J).v : ℕ) = q := by
    rw [eq_div_iff hD.ne'] at h2; exact h2
  rw [mul_comm]; exact h4

/-- The angle of a finite table is rational. -/
theorem complete_rational {α : ℝ} {J : ℕ} (hC : Complete α J) : ¬ Irrational α := by
  obtain ⟨-, q, h2, -⟩ := hC.rational
  rw [h2]
  rintro h
  exact h ⟨(q:ℚ) / (((row α J).u + (row α J).v : ℕ) : ℚ), by push_cast; ring⟩

section
variable {α z b : ℝ} {k : ℕ}

/-- **d_{D_k} = iπ f_{D_k} at a rational angle** (08_easyplane.tex:317-325), for every real b, from the second line of (3.19). -/
theorem RespPlane.response (h0 : 0 < α) (h1 : α ≤ 1/2) (hq : ¬ Irrational α) (hk1 : 1 ≤ k) (hk2 : (k:ℕ∞) ≤ len α) {x₀ : ℝ}
    {d : ℝ → ℂ} (hd : RespPlane α z k x₀ d) (b : ℝ) :
    d b = ((π * fDf α (fun j => (hole α b z j).fn) k x₀ : ℝ) : ℂ) * Complex.I ∧
      (d b).im / π = fDf α (fun j => (hole α b z j).fn) k x₀ := by
  obtain ⟨J, p, hC, hp⟩ := exists_numerator h0 h1 hq
  have hk : k ≤ J := by rw [← hC.isLen.eq_len] at hk2; exact_mod_cast hk2
  choose U T Tr H hcum using hd.coeff J p hC hp
  exact response_rational hC hp hk1 hk x₀ H hd.analytic hcum b

/-- **d_{D_k} = iπ f_{D_k} at an irrational angle** (08_easyplane.tex:464-466), from the rational angles by continuity in the
angle. -/
theorem RespAngle.response (h0 : 0 < α) (h1 : α ≤ 1/2) (hi : Irrational α) (hk : 1 ≤ k) {x₀ : ℝ} {d : ℝ → ℝ → ℂ}
    (hd : RespAngle α b z k x₀ d) :
    d α b = ((π * fDf α (fun j => (hole α b z j).fn) k x₀ : ℝ) : ℂ) * Complex.I ∧
      (d α b).im / π = fDf α (fun j => (hole α b z j).fn) k x₀ := by
  obtain ⟨a, h2, ha⟩ := rational_seq h0 h1 hi
  have hs := (inf_of_irrational h0 h1 hi).same ha (fun n => isLen_len (h2 n).1 (h2 n).2.1) k
  have hw : Tendsto a atTop (𝓝[Ioc 0 (1/2)] α) :=
    tendsto_nhdsWithin_iff.2 ⟨ha, Eventually.of_forall fun n => ⟨(h2 n).1, (h2 n).2.1⟩⟩
  have h3 := (tendsto_fX h0 h1 hi (fun n => (h2 n).1) (fun n => (h2 n).2.1) ha (tendsto_const_nhds (x := b))
    (tendsto_const_nhds (x := z)) hk).1.tendsto_at x₀
  have h4 : Tendsto (fun n => d (a n) b) atTop
      (𝓝 (((π * fDf α (fun j => (hole α b z j).fn) k x₀ : ℝ) : ℂ) * Complex.I)) := by
    refine (((Complex.continuous_ofReal.tendsto _).comp (h3.const_mul π)).mul_const Complex.I).congr' ?_
    filter_upwards [hs] with n h5
    exact ((hd.rational (a n) (h2 n).1 (h2 n).2.1 (h2 n).2.2 h5.1.le).response (h2 n).1 (h2 n).2.1 (h2 n).2.2 hk h5.1.le b).1.symm
  have h6 := tendsto_nhds_unique (hd.cont.tendsto.comp hw) h4
  refine ⟨h6, ?_⟩
  rw [h6, Complex.mul_I_im, Complex.ofReal_re, mul_div_cancel_left₀ _ Real.pi_ne_zero]

/-! ### The second identity -/

/-- The normal derivative at y = 0 of a function harmonic for |y| < T is continuous in x.  So if it is equal to a continuous
function for x ≠ 0, then also at x = 0. -/
theorem normal_of_ne {I : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (hI : InnerProductSpace.HarmonicOnNhd (fun w : ℂ => I w.re w.im) {w | |w.im| < T}) {g : ℝ → ℝ} (hg : Continuous g)
    (h : ∀ x, x ≠ 0 → HasDerivAt (I x) (g x) 0) (x : ℝ) : HasDerivAt (I x) (g x) 0 := by
  have h1 : ∀ x : ℝ, ContDiffAt ℝ 2 (fun w : ℂ => I w.re w.im) (x:ℂ) := fun x => (hI _ (by simpa using hT)).1
  have h2 : ∀ x : ℝ, HasDerivAt (I x) (fderiv ℝ (fun w : ℂ => I w.re w.im) (x:ℂ) Complex.I) 0 := fun x => by
    have h3 : HasFDerivAt (fun w : ℂ => I w.re w.im) (fderiv ℝ (fun w : ℂ => I w.re w.im) (x:ℂ))
        ((x:ℂ) + ((0:ℝ):ℂ) * Complex.I) := by
      rw [Complex.ofReal_zero, zero_mul, add_zero]
      exact ((h1 x).differentiableAt (by norm_num)).hasFDerivAt
    have h4 : HasDerivAt (fun y : ℝ => (x:ℂ) + y * Complex.I) Complex.I 0 := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0:ℝ))).mul_const Complex.I).const_add (x:ℂ)
    refine (HasFDerivAt.comp_hasDerivAt (0:ℝ) h3 h4).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    simp
  have h6 : Continuous fun x : ℝ => fderiv ℝ (fun w : ℂ => I w.re w.im) (x:ℂ) Complex.I :=
    continuous_iff_continuousAt.2 fun x =>
      (ContinuousAt.comp (g := fderiv ℝ fun w : ℂ => I w.re w.im) (f := fun x : ℝ => (x:ℂ))
        ((h1 x).fderiv_right (m := 1) (by norm_num)).continuousAt Complex.continuous_ofReal.continuousAt).clm_apply
          continuousAt_const
  have h7 := Continuous.ext_on (dense_compl_singleton (0:ℝ)) h6 hg fun x hx => (h2 x).unique (h x hx)
  exact (h2 x).congr_deriv (congrFun h7 x)

/-- **(3.16) with the closed forms (4.28)**: if Im d_{D_k}/π = f_{D_k} on the midline for x ≠ 0, then the data (3.16) are the same
as the data with π⁻¹∂_y I(x,0) = X_{D_k}(x) for every real x, X_{D_k} from (4.28).  By `Ang.exists_I` there is a function with
these data, and it is unique in the strip. -/
theorem normalData_iff (h0 : 0 < α) (h1 : α ≤ 1/2) (hk1 : 1 ≤ k) (hk2 : (k:ℕ∞) ≤ len α) {d : ℝ → ℂ} {I : ℝ → ℝ → ℝ}
    (hd : ∀ x, x ≠ 0 → (d x).im / π = fDf α (fun j => (hole α b z j).fn) k x) :
    NormalData α k d I ↔ Ang.DataRow α b z k I := by
  have hL := isLen_len h0 h1
  have key : ∀ x, x ≠ 0 → (d x).im + deriv (fun y => Ang.edgeH α ((row α k).u + (row α k).v) (Ang.wP α k (x, y))) 0 =
      π * XDf α (fun j => (hole α b z j).fn) k x := fun x hx => by
    rw [Ang.XDf_normal (hL.adm hk1 hk2) hk1 le_rfl, mul_add, mul_inv_cancel_left₀ Real.pi_ne_zero, ← hd x hx,
      mul_div_cancel₀ _ Real.pi_ne_zero]
  exact ⟨fun h => ⟨h.harm, h.zero, normal_of_ne (mul_pos Real.pi_pos (hL.c_pos hk1 hk2)) h.harm
      ((fX_ft h0 h1 b z hk1 hk2).2.1.1.const_mul π) fun x hx => (h.normal x hx).congr_deriv (key x hx)⟩,
    fun h => ⟨h.harm, h.zero, fun x hx => (h.normal x).congr_deriv (key x hx).symm⟩⟩

/-- **The two identities of (4.28) at a rational angle** (08_easyplane.tex:156-170, 317-333).  Let d(x; b) satisfy the second line
of (3.19) for every real x ≠ 0, and let I have the data (3.16) for d.  Then Im d_{D_k}/π = f_{D_k} on the midline for x ≠ 0 and
∂_y I(x,y) = π C_{y/π} X_{D_k}(x) for |y| < πc_k. -/
theorem planeX_rational (h0 : 0 < α) (h1 : α ≤ 1/2) (hq : ¬ Irrational α) (hk1 : 1 ≤ k) (hk2 : (k:ℕ∞) ≤ len α)
    {d : ℝ → ℝ → ℂ} (hd : ∀ x, x ≠ 0 → RespPlane α z k x (d x)) {I : ℝ → ℝ → ℝ} (hI : NormalData α k (fun x => d x b) I) :
    (∀ x, x ≠ 0 → (d x b).im / π = fDf α (fun j => (hole α b z j).fn) k x) ∧
      ∀ x y : ℝ, |y| < π * (row α k).c → HasDerivAt (I x) (π * (mulC (XS α b z k) y x).re) y := by
  have h2 := fun x hx => ((hd x hx).response h0 h1 hq hk1 hk2 b).2
  have h3 := (normalData_iff h0 h1 hk1 hk2 h2).1 hI
  exact ⟨h2, (prop_4_6_continuation h0 h1 b z hk1 hk2 h3.harm h3.zero h3.normal).1⟩

/-- **The two identities of (4.28) at an irrational angle** (08_easyplane.tex:464-466).  Let d(x; a, b) be the function (3.12) at
the angle a, with the input `RespAngle` for every real x ≠ 0, and let I have the data (3.16) at the angle α for d(·; α, b).  Then
Im d_{D_k}/π = f_{D_k} on the midline for x ≠ 0 and ∂_y I(x,y) = π C_{y/π} X_{D_k}(x) for |y| < πc_k. -/
theorem planeX_irrational (h0 : 0 < α) (h1 : α ≤ 1/2) (hi : Irrational α) (hk : 1 ≤ k) {d : ℝ → ℝ → ℝ → ℂ}
    (hd : ∀ x, x ≠ 0 → RespAngle α b z k x (d x)) {I : ℝ → ℝ → ℝ} (hI : NormalData α k (fun x => d x α b) I) :
    (∀ x, x ≠ 0 → (d x α b).im / π = fDf α (fun j => (hole α b z j).fn) k x) ∧
      ∀ x y : ℝ, |y| < π * (row α k).c → HasDerivAt (I x) (π * (mulC (XS α b z k) y x).re) y := by
  have hk2 : (k:ℕ∞) ≤ len α := by rw [(len_eq_top_iff h0 h1).2 hi]; exact le_top
  have h2 := fun x hx => ((hd x hx).response h0 h1 hi hk).2
  have h3 := (normalData_iff h0 h1 hk hk2 h2).1 hI
  exact ⟨h2, (prop_4_6_continuation h0 h1 b z hk hk2 h3.harm h3.zero h3.normal).1⟩

end

#print axioms exists_numerator
#print axioms complete_rational
#print axioms RespPlane.response
#print axioms RespAngle.response
#print axioms normal_of_ne
#print axioms normalData_iff
#print axioms planeX_rational
#print axioms planeX_irrational

end XXZ.AnnalsGibbs.TBA.Plane
end
