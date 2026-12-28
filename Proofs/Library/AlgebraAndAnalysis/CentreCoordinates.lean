import XXZ.Paper93BCentreOrigin

/-!
# The centre map in the coordinates of Step 61

For r = 0 the two coefficient blocks both have length k. Compare the
actual Fréchet derivative of atCenter with the polynomial variation of
Step 93B §7.3. Both input and output indices retain their original order.
-/
noncomputable section
open Finset Polynomial Lagrange
open XXZ.Step61.Auxiliary (Values first second ordinary centerPolynomial atCenter)
open XXZ.Step61.Chart (monic_degree line_has_deriv)
open XXZ.Step65.Orbits.Nodes (Frame lower lower_degree lower_coeff first_eq second_eq
  monic_shift lower_shift)
open XXZ.Step65.Det.Isotropic (res)
namespace XXZ.Paper93B.Centre

variable {k : ℕ}

theorem auxiliary_first (x : Values k 0) : (first x).IsMonicOfDegree k := by
  rw [first_eq x]
  exact ⟨(monic_degree _).2,(monic_degree _).1⟩

theorem auxiliary_second (x : Values k 0) : (second ordinary x).degree < k := by
  rw [second_eq x]
  exact lower_degree _

theorem auxiliary_centre (x : Values k 0) :
    centerPolynomial x = centre (first x) (second ordinary x) := by
  have h : XXZ.Step61.Auxiliary.scalar x = 1 := by
    change MvPolynomial.eval x (XXZ.Step61.Auxiliary.A k k) = 1
    simp [XXZ.Step61.Auxiliary.A]
  rw [centerPolynomial,h,map_one,centre,Polynomial.wronskian]
  ring

abbrev auxiliaryMap (k : ℕ) (x : Values k 0) : Values k 0 :=
  fun i => MvPolynomial.eval x (atCenter k 0 i)

private theorem auxDirections (j : Blocks k) :
    lower ((Pi.single j (1:ℂ) : Blocks k → ℂ) ∘ Sum.inl) = varyP k j ∧
    lower ((Pi.single j (1:ℂ) : Blocks k → ℂ) ∘ Sum.inr) = varyS k j := by
  rcases j with j|j <;> constructor <;> ext n <;> by_cases hn : n < k
  all_goals
    simp [lower_coeff,hn,Pi.single_apply,varyP,varyS,coeff_X_pow,Fin.ext_iff,eq_comm]
  all_goals omega

private theorem auxLine (x : Values k 0) (i j : Blocks k) (t : ℂ) :
    auxiliaryMap k (x + t • Pi.single j 1) i =
    (centre (first x + Polynomial.C t * varyP k j)
      (second ordinary x + Polynomial.C t * varyS k j)).coeff (degrees k i).val := by
  let v : Values k 0 := Pi.single j 1
  have hl (y : Values k 0) : auxiliaryMap k y i =
      (centerPolynomial y).coeff (degrees k i).val :=
    (XXZ.Step61.Auxiliary.centerPolynomial_low y i).symm
  rw [hl,auxiliary_centre,first_eq,second_eq,first_eq x,second_eq x]
  have h₁ : (x+t • v) ∘ Sum.inl = (x ∘ Sum.inl) + t • (v ∘ Sum.inl) := rfl
  have h₂ : (x+t • v) ∘ Sum.inr = (x ∘ Sum.inr) + t • (v ∘ Sum.inr) := rfl
  rw [h₁,h₂,monic_shift,lower_shift]
  dsimp only [v]
  rw [(auxDirections j).1,(auxDirections j).2]

/-- Equality of the full matrices, before taking determinants. -/
theorem auxiliary_matrix (x : Values k 0) :
    LinearMap.toMatrix' (fderiv ℂ (auxiliaryMap k) x).toLinearMap =
      coefficientJacobian (first x) (second ordinary x) k := by
  have ha : AnalyticAt ℂ (auxiliaryMap k) x :=
    XXZ.Step61.Chart.Family.mv_map analyticAt_id (atCenter k 0)
  ext i j
  have hd := ha.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (line_has_deriv x (Pi.single j 1)) (by simp)
  have hi := hasDerivAt_pi.mp hd i
  rw [LinearMap.toMatrix'_apply,coefficientJacobian_entry]
  simp only [Function.comp_apply,auxLine x i j] at hi
  exact hi.deriv.symm

variable {ι : Type} [Fintype ι] [DecidableEq ι] {z : ι → ℂ}

theorem auxiliary_jacobian (x : Values k 0)
    (hn : Fintype.card ι = 2*k) (hk : 0 < k)
    (hz : Function.Injective z) (hz0 : ∀ i, z i ≠ 0)
    (hf : centerPolynomial x = nodal univ z) :
    G z (nodeValues z (first x) (second ordinary x)) = 0 ∧
    ‖(LinearMap.toMatrix' (fderiv ℂ (auxiliaryMap k) x).toLinearMap).det‖ =
      ‖res (first x) (second ordinary x)‖ *
      ‖(LinearMap.toMatrix' (fderiv ℂ (G z)
        (nodeValues z (first x) (second ordinary x))).toLinearMap).det‖ := by
  rw [auxiliary_matrix]
  exact centre_jacobian hn hk hz hz0 (auxiliary_first x) (auxiliary_second x)
    ((auxiliary_centre x).symm.trans hf)

theorem auxiliary_jacobian_ne_zero (x : Values k 0) {l : ι → ℝ}
    (hn : Fintype.card ι = 2*k) (hk : 0 < k)
    (hl : (∀ i, 0 < l i) ∨ ∀ i, l i < 0) (hz : Function.Injective l)
    (hf : centerPolynomial x = nodal univ (fun i => (l i:ℂ))) :
    (LinearMap.toMatrix' (fderiv ℂ (auxiliaryMap k) x).toLinearMap).det ≠ 0 := by
  rw [auxiliary_matrix]
  exact centre_jacobian_ne_zero hn hk hl hz (auxiliary_first x) (auxiliary_second x)
    ((auxiliary_centre x).symm.trans hf)

/-- Normalized product using the actual derivative in Step 61. -/
def auxiliaryProduct {α : Type} [Fintype α] (k : ℕ)
    (x : α → Values k 0) (w : α → ℕ) : ℂ :=
  (Rational.Z k:ℂ) * ∏ a,
    (LinearMap.toMatrix' (fderiv ℂ (auxiliaryMap k) (x a)).toLinearMap).det ^ w a

theorem auxiliary_product {α : Type} [Fintype α] (x : α → Values k 0) (w : α → ℕ) :
    auxiliaryProduct k x w =
      jacobianProduct k (fun a => first (x a)) (fun a => second ordinary (x a)) w := by
  simp only [auxiliaryProduct,auxiliary_matrix,jacobianProduct]

/-- Apply the finite estimate to preimages in the original coefficient
    coordinates. The equation is checked on the whole polynomial. -/
theorem auxiliary_lower {α : Type} [Fintype α] (f : Frame) (hb : f.bounded)
    (x : α → Values f.k 0) (w : α → ℕ) {l : ι → ℝ}
    (hl : (∀ i, 0 < l i) ∨ ∀ i, l i < 0) (hz : Function.Injective l)
    (hzf : centerPolynomial f.x.2.1 = nodal univ (fun i => (l i:ℂ)))
    (hf : ∀ a, centerPolynomial (x a) = centerPolynomial f.x.2.1)
    (hw : ∑ a, w a = f.k.centralBinom) {A : ℕ} (hc : ∀ i, ‖(l i:ℂ)‖ ≤ (f.n:ℝ)^A) :
    -(41+(A:ℝ)) * f.n * Real.log (2*f.n) ≤ (Real.log ‖auxiliaryProduct f.k x w‖ -
      Real.log ‖resultantProduct f.k (fun a => first (x a))
        (fun a => second ordinary (x a)) w‖) / f.k.centralBinom := by
  rw [auxiliary_product]
  exact frame_lower f hb hl hz hzf (fun a => auxiliary_first (x a))
    (fun a => auxiliary_second (x a)) (fun a => (auxiliary_centre (x a)).symm.trans (hf a)) hw hc

section PolynomialSolutions
open XXZ.Step61.Auxiliary (localFibre badCenter center_restriction)
open XXZ.Step61.Orbit (coord coord_first coord_second)
open XXZ.Step61.Limit (segment center_eq)
open XXZ.Step61.Dimension (low low_eq)

variable {f P S : ℂ[X]}


abbrev polynomialFibre (k : ℕ) (f : ℂ[X]) :=
  {u : ℂ[X] × ℂ[X] // u.1.IsMonicOfDegree k ∧ u.2.degree < k ∧ centre u.1 u.2 = f}

abbrev auxiliaryFibre (k : ℕ) (f : ℂ[X]) :=
  localFibre k 0 (segment k k 0 (low k f))

theorem fibre_equation (hf : f.IsMonicOfDegree (2*k)) (x : auxiliaryFibre k f) :
    centerPolynomial x.val = f :=
  (center_eq (le_refl k) (low k f) x).trans (low_eq hf.monic hf.natDegree_eq)

private theorem decode (hp : P.IsMonicOfDegree k) (hs : S.degree < k) :
    first (coord k k 1 P S) = P ∧ second ordinary (coord k k 1 P S) = S := by
  have hd : S.natDegree ≤ k := by
    by_cases h : S = 0
    · simp [h]
    exact ((natDegree_lt_iff_degree_lt h).mpr hs).le
  exact ⟨coord_first hp.monic hp.natDegree_eq 1 k S,
    coord_second (le_refl k) P 1 hd
      ((degree_lt_iff_coeff_zero _ _).mp hs k le_rfl) (by omega)⟩

private def encodePair (u : polynomialFibre k f) : auxiliaryFibre k f := by
  refine ⟨coord k k 1 u.val.1 u.val.2, Nat.zero_le k, XXZ.Step61.Chart.member (Nat.zero_le k) _ ?_⟩
  have h := decode u.property.1 u.property.2.1
  rw [auxiliary_centre,h.1,h.2]
  exact u.property.2.2

def fibreEquiv (hf : f.IsMonicOfDegree (2*k)) : auxiliaryFibre k f ≃ polynomialFibre k f where
  toFun x := ⟨(first x.val,second ordinary x.val),auxiliary_first x.val,auxiliary_second x.val,
    (auxiliary_centre x.val).symm.trans (fibre_equation hf x)⟩
  invFun := encodePair
  left_inv x := by
    apply Subtype.ext
    have h := XXZ.Step61.Nearby.coord_inv x.val ordinary
    have he : XXZ.Step61.Auxiliary.scalar x.val = 1 := by
      change MvPolynomial.eval x.val (XXZ.Step61.Auxiliary.A k k) = 1
      simp [XXZ.Step61.Auxiliary.A]
    rw [he] at h
    exact h
  right_inv u := by
    apply Subtype.ext
    exact Prod.ext (decode u.property.1 u.property.2.1).1 (decode u.property.1 u.property.2.1).2

theorem generic_index (hf : f.IsMonicOfDegree (2*k))
    (hb : MvPolynomial.eval (segment k k 0 (low k f)) (badCenter k 0) ≠ 0) :
    Nonempty (Fin k.centralBinom ≃ polynomialFibre k f) := by
  obtain ⟨e⟩ := ((center_restriction (Nat.zero_le k)).2 _ hb).1
  let i : Fin k.centralBinom ≃ auxiliaryFibre k f :=
    ⟨fun a => ⟨(e a).val,Nat.zero_le k,(e a).property⟩,
     fun x => e.symm ⟨x.val,x.property.2⟩,
     fun a => e.symm_apply_apply a,fun x => by
       apply Subtype.ext
       have he := congrArg Subtype.val (e.apply_symm_apply ⟨x.val,x.property.2⟩)
       exact he⟩
  exact ⟨i.trans (fibreEquiv hf)⟩

end PolynomialSolutions

end XXZ.Paper93B.Centre
end
