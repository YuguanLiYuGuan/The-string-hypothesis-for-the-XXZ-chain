import Bridge.Column
import StringsIX.QtmCloseAngle
import AnnalsGibbs.ClaudeTBAElimP

/-!
The column with n temperature pairs at a rational angle α = p/s: the data (3.20)-(3.23), (4.29) and the function Λ of (3.19).

The eigenvalues are those of `ColumnTrace` for the weight sinh and η = πα i, as in `Bridge.Column`; the closing relation is
`StringsIX.QtmClose.Angle.closure`.  `fusionP` gives every field of `Plane.FusionP` for all n and all real z.  The period 2πi and
the degree of 𝒯_D in e^{y/2}, with extreme coefficients that do not depend on λ, are proved here from the definition of the
column, since the displacements ±(η + λ_i/2) of all sites have the sum zero.  `LamP_leading` identifies Λ.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Filter
open scoped Topology ContDiff Real

namespace XXZ.AnnalsGibbs.TBA.Bridge
open Distinct.ColumnTrace
open XXZ.Bethe
open XXZ.Step61.Site.Fusion.Spin (slot)

/-! ### Laurent polynomials in e^{y/2} -/

section Laurent
variable {Λ : Type} [TopologicalSpace Λ] [Zero Λ]

/-- F(λ;y) is a Laurent polynomial in e^{y/2} of degree N with coefficients continuous at λ = 0; P and Q are its extreme
coefficients. -/
def Lau (N : ℕ) (F : Λ → ℂ → ℂ) (P Q : Λ → ℂ) : Prop := ∃ C : ℤ → Λ → ℂ, (∀ m, ContinuousAt (C m) 0) ∧
  (∀ m, m ∉ Finset.Icc (-N:ℤ) N → ∀ l, C m l = 0) ∧ (∀ l, C N l = P l) ∧ (∀ l, C (-N) l = Q l) ∧
    ∀ l y, F l y = ∑ m ∈ Finset.Icc (-N:ℤ) N, C m l * Complex.exp (m*y/2)

theorem Lau.congr {N : ℕ} {F G : Λ → ℂ → ℂ} {P P' Q Q' : Λ → ℂ} (h : Lau N F P Q) (h1 : ∀ l y, G l y = F l y)
    (h2 : ∀ l, P' l = P l) (h3 : ∀ l, Q' l = Q l) : Lau N G P' Q' := by
  rwa [show G = F from funext fun l => funext (h1 l), show P' = P from funext h2, show Q' = Q from funext h3]

theorem Lau.zero (N : ℕ) : Lau N (fun (_ : Λ) _ => 0) (fun _ => 0) fun _ => 0 :=
  ⟨fun _ _ => 0, fun _ => continuousAt_const, fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => by simp⟩

theorem Lau.add {N : ℕ} {F G : Λ → ℂ → ℂ} {P P' Q Q' : Λ → ℂ} (h : Lau N F P Q) (h' : Lau N G P' Q') :
    Lau N (fun l y => F l y + G l y) (fun l => P l + P' l) fun l => Q l + Q' l := by
  obtain ⟨C, c1, c2, c3, c4, c5⟩ := h
  obtain ⟨D, d1, d2, d3, d4, d5⟩ := h'
  refine ⟨fun m l => C m l + D m l, fun m => (c1 m).add (d1 m), fun m hm l => by beta_reduce; rw [c2 m hm, d2 m hm, add_zero],
    fun l => by beta_reduce; rw [c3, d3], fun l => by beta_reduce; rw [c4, d4], fun l y => ?_⟩
  beta_reduce
  rw [c5, d5, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ => (add_mul _ _ _).symm

theorem Lau.smul {N : ℕ} {F : Λ → ℂ → ℂ} {P Q : Λ → ℂ} (c : ℂ) (h : Lau N F P Q) :
    Lau N (fun l y => c * F l y) (fun l => c * P l) fun l => c * Q l := by
  obtain ⟨C, c1, c2, c3, c4, c5⟩ := h
  refine ⟨fun m l => c * C m l, fun m => (c1 m).const_mul c, fun m hm l => by beta_reduce; rw [c2 m hm, mul_zero],
    fun l => by beta_reduce; rw [c3], fun l => by beta_reduce; rw [c4], fun l y => ?_⟩
  beta_reduce
  rw [c5, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => (mul_assoc _ _ _).symm

theorem Lau.fsum {N : ℕ} (s : Finset ℕ) {F : ℕ → Λ → ℂ → ℂ} {P Q : ℕ → Λ → ℂ} (h : ∀ k ∈ s, Lau N (F k) (P k) (Q k)) :
    Lau N (fun l y => ∑ k ∈ s, F k l y) (fun l => ∑ k ∈ s, P k l) fun l => ∑ k ∈ s, Q k l := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Lau.zero N
  | insert i s hi ih =>
    refine ((h i (Finset.mem_insert_self _ _)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk))).congr ?_ ?_ ?_ <;>
      intros <;> rw [Finset.sum_insert hi]

theorem shift_sum {G : ℤ → ℂ} {N : ℕ} (hG : ∀ m, m ∉ Finset.Icc (-N:ℤ) N → G m = 0) {r : ℤ} (h1 : -1 ≤ r) (h2 : r ≤ 1) :
    ∑ m ∈ Finset.Icc (-(N+1:ℕ):ℤ) (N+1:ℕ), G (m + r) = ∑ m ∈ Finset.Icc (-N:ℤ) N, G m := by
  symm
  refine Finset.sum_of_injOn (fun m => m - r) (fun a _ b _ h => by simpa using h) (fun m hm => ?_) (fun m _ hm => ?_)
    fun m _ => by simp
  · have := Finset.mem_Icc.1 hm
    refine Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨?_, ?_⟩) <;> push_cast <;> omega
  · refine hG _ fun h => hm ⟨m + r, h, by simp⟩

theorem Lau.wide {N : ℕ} {F : Λ → ℂ → ℂ} {P Q : Λ → ℂ} (h : Lau N F P Q) : Lau (N+1) F (fun _ => 0) fun _ => 0 := by
  obtain ⟨C, c1, c2, c3, c4, c5⟩ := h
  refine ⟨C, c1, fun m hm => c2 m fun h => hm ?_, c2 _ ?_, c2 _ ?_, fun l y => ?_⟩
  · rw [Finset.mem_Icc] at h ⊢; push_cast; omega
  · rw [Finset.mem_Icc]; push_cast; omega
  · rw [Finset.mem_Icc]; push_cast; omega
  · have := shift_sum (G := fun m => C m l * Complex.exp (m*y/2)) (N := N) (fun m hm => by rw [c2 m hm, zero_mul])
      (r := 0) (by norm_num) (by norm_num)
    rw [c5, ← this]; simp only [add_zero]

theorem Lau.up {N : ℕ} {F : Λ → ℂ → ℂ} {P Q a b : Λ → ℂ} (ha : ContinuousAt a 0) (hb : ContinuousAt b 0) (h : Lau N F P Q) :
    Lau (N+1) (fun l y => (a l * Complex.exp (y/2) + b l * Complex.exp (-(y/2))) * F l y) (fun l => a l * P l)
      fun l => b l * Q l := by
  obtain ⟨C, c1, c2, c3, c4, c5⟩ := h
  refine ⟨fun m l => a l * C (m + -1) l + b l * C (m + 1) l, fun m => (ha.mul (c1 _)).add (hb.mul (c1 _)), fun m hm l => ?_,
    fun l => ?_, fun l => ?_, fun l y => ?_⟩
  · rw [Finset.mem_Icc] at hm
    push_cast at hm
    beta_reduce
    rw [c2 (m + -1) (by rw [Finset.mem_Icc]; omega), c2 (m+1) (by rw [Finset.mem_Icc]; omega)]; ring
  · beta_reduce
    rw [show (((N+1:ℕ):ℤ) + -1) = N by push_cast; ring, c3, c2 _ (by rw [Finset.mem_Icc]; push_cast; omega)]; ring
  · beta_reduce
    rw [show (-((N+1:ℕ):ℤ) + 1) = -N by push_cast; ring, c4, c2 _ (by rw [Finset.mem_Icc]; push_cast; omega)]; ring
  · have s1 := shift_sum (G := fun m => C m l * Complex.exp (m*y/2)) (N := N) (fun m hm => by rw [c2 m hm, zero_mul])
      (r := -1) (by norm_num) (by norm_num)
    have s2 := shift_sum (G := fun m => C m l * Complex.exp (m*y/2)) (N := N) (fun m hm => by rw [c2 m hm, zero_mul])
      (r := 1) (by norm_num) (by norm_num)
    beta_reduce
    rw [c5, add_mul]
    nth_rw 1 [← s1]
    rw [← s2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    have e1 : Complex.exp (y/2) * Complex.exp (((m + -1 : ℤ) : ℂ)*y/2) = Complex.exp (m*y/2) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have e2 : Complex.exp (-(y/2)) * Complex.exp (((m + 1 : ℤ) : ℂ)*y/2) = Complex.exp (m*y/2) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    linear_combination a l * C (m + -1) l * e1 + b l * C (m + 1) l * e2

variable {ι : Type} [DecidableEq ι]

/-- **The degree of the ordered product of sinh weights in e^{y/2}**; the extreme coefficients depend on λ only through Σξ_i
and w. -/
theorem ordered_lau {ξ : Λ → ι → ℂ} {w : Λ → SpinAmplitudes ι} (hξ : ∀ i, ContinuousAt (fun l => ξ l i) 0)
    (hw : ∀ u, ContinuousAt (fun l => w l u) 0) (m : ℕ) (η : ℂ) (k : ℕ) (a : List ι) : ∀ (j : ℕ) (u : ι → Bool), ∃ κ κ' : ℂ,
      Lau a.length (fun l y => ordered Complex.sinh m η (fun i => (ξ l i - y - m*η)/2) a (slot k (w l)) j u)
        (fun l => κ * Complex.exp (-((a.map (ξ l)).sum/2)) * w l u) fun l => κ' * Complex.exp ((a.map (ξ l)).sum/2) * w l u := by
  induction a with
  | nil =>
    intro j u
    by_cases h : j = k
    · refine ⟨1, 1, fun m l => if m = 0 then w l u else 0, fun m => ?_, fun m hm l => ?_, fun l => ?_, fun l => ?_, fun l y => ?_⟩
      · by_cases h0 : m = 0
        · simpa [h0] using hw u
        · simp only [ite_eq_right h0]; exact continuousAt_const
      · have : m ≠ 0 := by rintro rfl; exact hm (by simp)
        simp [this]
      · simp
      · simp
      · change slot k (w l) j u = _
        simp [slot, h]
    · refine ⟨0, 0, (Lau.zero 0).congr (fun l y => ?_) (fun l => by ring) fun l => by ring⟩
      change slot k (w l) j u = _
      simp [slot, h]
  | cons i a ih =>
    intro j u
    -- the diagonal term
    have diag : ∀ r : ℕ, ∃ κ κ' : ℂ, Lau (a.length+1)
        (fun l y => Complex.sinh ((ξ l i - y - m*η)/2 + r*η) *
          ordered Complex.sinh m η (fun i => (ξ l i - y - m*η)/2) a (slot k (w l)) j u)
        (fun l => κ * Complex.exp (-(((i :: a).map (ξ l)).sum/2)) * w l u)
        fun l => κ' * Complex.exp (((i :: a).map (ξ l)).sum/2) * w l u := fun r => by
      obtain ⟨κ, κ', h⟩ := ih j u
      have ha : ContinuousAt (fun l => -Complex.exp (-((ξ l i - m*η)/2 + r*η))/2) 0 := by have := hξ i; fun_prop
      have hb : ContinuousAt (fun l => Complex.exp ((ξ l i - m*η)/2 + r*η)/2) 0 := by have := hξ i; fun_prop
      refine ⟨-Complex.exp (m*η/2 - r*η)/2 * κ, Complex.exp (-(m*η/2 - r*η))/2 * κ', (Lau.up ha hb h).congr (fun l y => ?_)
        (fun l => ?_) fun l => ?_⟩
      · congr 1
        unfold Complex.sinh
        have e1 : Complex.exp ((ξ l i - y - m*η)/2 + r*η) = Complex.exp ((ξ l i - m*η)/2 + r*η) * Complex.exp (-(y/2)) := by
          rw [← Complex.exp_add]; congr 1; ring
        have e2 : Complex.exp (-((ξ l i - y - m*η)/2 + r*η)) = Complex.exp (-((ξ l i - m*η)/2 + r*η)) * Complex.exp (y/2) := by
          rw [← Complex.exp_add]; congr 1; ring
        rw [e1, e2]; ring
      · have e : Complex.exp (-(((i :: a).map (ξ l)).sum/2)) * Complex.exp (m*η/2 - r*η) =
            Complex.exp (-((ξ l i - m*η)/2 + r*η)) * Complex.exp (-((a.map (ξ l)).sum/2)) := by
          rw [← Complex.exp_add, ← Complex.exp_add, List.map_cons, List.sum_cons]; congr 1; ring
        linear_combination (-κ * w l u / 2) * e
      · have e : Complex.exp (((i :: a).map (ξ l)).sum/2) * Complex.exp (-(m*η/2 - r*η)) =
            Complex.exp ((ξ l i - m*η)/2 + r*η) * Complex.exp ((a.map (ξ l)).sum/2) := by
          rw [← Complex.exp_add, ← Complex.exp_add, List.map_cons, List.sum_cons]; congr 1; ring
        linear_combination (κ' * w l u / 2) * e
    -- the other term
    have off : ∀ (c : ℂ) (j' : ℕ) (u' : ι → Bool), Lau (a.length+1)
        (fun l y => c * ordered Complex.sinh m η (fun i => (ξ l i - y - m*η)/2) a (slot k (w l)) j' u') (fun _ => 0) fun _ => 0 :=
      fun c j' u' => by
        obtain ⟨κ, κ', h⟩ := ih j' u'
        exact (h.smul c).wide
    have both : ∀ {F G : Λ → ℂ → ℂ} (r : ℕ), (∀ l y, F l y = Complex.sinh ((ξ l i - y - m*η)/2 + r*η) *
          ordered Complex.sinh m η (fun i => (ξ l i - y - m*η)/2) a (slot k (w l)) j u + G l y) →
        Lau (a.length+1) G (fun _ => 0) (fun _ => 0) → ∃ κ κ' : ℂ, Lau (i :: a).length F
          (fun l => κ * Complex.exp (-(((i :: a).map (ξ l)).sum/2)) * w l u)
          fun l => κ' * Complex.exp (((i :: a).map (ξ l)).sum/2) * w l u := fun r h1 h2 => by
      obtain ⟨κ, κ', h⟩ := diag r
      exact ⟨κ, κ', (h.add h2).congr h1 (fun l => (add_zero _).symm) fun l => (add_zero _).symm⟩
    cases hu : u i
    · by_cases hj : 0 < j
      · refine both (m-j) (fun l y => ?_) (off (Complex.sinh (j*η)) (j-1) (Function.update u i true))
        change localAction Complex.sinh m η ((ξ l i - y - m*η)/2) i
          (ordered Complex.sinh m η (fun i => (ξ l i - y - m*η)/2) a (slot k (w l))) j u = _
        unfold localAction
        rw [ite_eq_right (by rw [hu]; simp), ite_eq_left hj]
      · refine both (m-j) (fun l y => ?_) (Lau.zero _)
        change localAction Complex.sinh m η ((ξ l i - y - m*η)/2) i
          (ordered Complex.sinh m η (fun i => (ξ l i - y - m*η)/2) a (slot k (w l))) j u = _
        unfold localAction
        rw [ite_eq_right (by rw [hu]; simp), ite_eq_right hj]
    · by_cases hj : j < m
      · refine both j (fun l y => ?_) (off (Complex.sinh ((m-j:ℕ)*η)) (j+1) (Function.update u i false))
        change localAction Complex.sinh m η ((ξ l i - y - m*η)/2) i
          (ordered Complex.sinh m η (fun i => (ξ l i - y - m*η)/2) a (slot k (w l))) j u = _
        unfold localAction
        rw [ite_eq_left hu, ite_eq_left hj]
      · refine both j (fun l y => ?_) (Lau.zero _)
        change localAction Complex.sinh m η ((ξ l i - y - m*η)/2) i
          (ordered Complex.sinh m η (fun i => (ξ l i - y - m*η)/2) a (slot k (w l))) j u = _
        unfold localAction
        rw [ite_eq_left hu, ite_eq_right hj]

end Laurent

/-! ### The data at a rational angle -/

section Rational
open XXZ.StringsIX.QtmClose (Angle)

theorem column_lau {Λ ι : Type} [TopologicalSpace Λ] [Zero Λ] [DecidableEq ι] {t z : ℝ} {ξ : Λ → ι → ℂ} {w : Λ → SpinAmplitudes ι}
    (hξ : ∀ i, ContinuousAt (fun l => ξ l i) 0) (hw : ∀ u, ContinuousAt (fun l => w l u) 0) (m : ℕ) (a : List ι) (x : ι → Bool) :
    ∃ κ κ' : ℂ, Lau a.length (fun l y => column (Q.hyperbolic t) z (ξ l) a m y (w l) x)
      (fun l => κ * Complex.exp (-((a.map (ξ l)).sum/2)) * w l x) fun l => κ' * Complex.exp ((a.map (ξ l)).sum/2) * w l x := by
  choose κ κ' h using fun k => ordered_lau hξ hw m (Q.hyperbolic t).η k a k x
  refine ⟨twist z m * ∑ k ∈ Finset.range (m+1), Complex.exp z ^ k * κ k,
    twist z m * ∑ k ∈ Finset.range (m+1), Complex.exp z ^ k * κ' k,
    ((Lau.fsum (Finset.range (m+1)) fun k _ => (h k).smul (Complex.exp z ^ k)).smul (twist z m)).congr (fun l y => rfl)
      (fun l => ?_)
      fun l => ?_⟩
  · rw [mul_assoc, mul_assoc, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  · rw [mul_assoc, mul_assoc, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring

theorem shift_sum_zero (W : Q.Weights) {n : ℕ} (b : Variables n) : ((pairs n).map (shift W b)).sum = 0 := by
  have h : ∀ l : List (Fin n), ((l.product [false, true]).map (shift W b)).sum = 0 := fun l => by
    induction l with
    | nil => rfl
    | cons i l ih =>
      change shift W b (i, false) + (shift W b (i, true) + ((l.product [false, true]).map (shift W b)).sum) = 0
      rw [ih]
      change (W.η + W.s W.η * b i) + (-(W.η + W.s W.η * b i) + 0) = 0
      ring
  exact h _

theorem sinh_flip (u : ℂ) : Complex.sinh (u - π * Complex.I) = - Complex.sinh u := by
  rw [Complex.sinh_sub, Complex.cosh_mul_I, Complex.sinh_mul_I, Complex.cos_pi, Complex.sin_pi]; ring

theorem dimD_two (α : ℝ) : Plane.Src.dimD α 1 = 2 := rfl

theorem downS_one (α : ℝ) (n : ℕ) : Plane.downS α (fun _ : Fin n => 1) = n := by
  unfold Plane.downS
  simp only [dimD_two]
  simp

theorem remS_two (α : ℝ) {n : ℕ} (D : ℕ) (lam : Fin n → ℂ) (y : ℂ) : Plane.remS α (fun _ : Fin n => 1) (fun _ => 0) D lam y =
    ∏ ν, Column.two (Plane.etaP α) (Column.Qs Raw.phiH (Plane.etaP α) (2-D)) (0 - y) (lam ν) := by
  unfold Plane.remS Column.rem
  refine Finset.prod_congr rfl fun ν _ => ?_
  rw [dimD_two, (Plane.Src.thermal_row α).2]
  congr 1; push_cast; ring

section General
variable {W : Q.Weights} (hW : Physical W) (hw : W.s W.η ≠ 0) (z : ℝ) {n : ℕ} {α : ℝ} (hη : Plane.etaP α = W.η)
  (hϕ : Raw.phiH = Distinct.phi W)
include hη hϕ

theorem vac_two (D : ℕ) (y : ℂ) : (∏ ν : Fin n, Column.Qs Raw.phiH (Plane.etaP α) (Plane.Src.dimD α ((fun _ => 1) ν) - 1)
      (((fun _ => (0:ℝ)) ν : ℝ) + Plane.phD α ((fun _ => 1) ν) * Complex.I - y + D * Plane.etaP α) *
    Column.Qs Raw.phiH (Plane.etaP α) (Plane.Src.dimD α ((fun _ => 1) ν) - 1)
      (((fun _ => (0:ℝ)) ν : ℝ) + Plane.phD α ((fun _ => 1) ν) * Complex.I - y - D * Plane.etaP α)) =
    Distinct.gFactor W D y ^ n := by
  have e : ∀ ν : Fin n, Column.Qs Raw.phiH (Plane.etaP α) (Plane.Src.dimD α ((fun _ => 1) ν) - 1)
        (((fun _ => (0:ℝ)) ν : ℝ) + Plane.phD α ((fun _ => 1) ν) * Complex.I - y + D * Plane.etaP α) *
      Column.Qs Raw.phiH (Plane.etaP α) (Plane.Src.dimD α ((fun _ => 1) ν) - 1)
        (((fun _ => (0:ℝ)) ν : ℝ) + Plane.phD α ((fun _ => 1) ν) * Complex.I - y - D * Plane.etaP α) =
      Distinct.gFactor W D y := fun ν => by
    beta_reduce
    rw [dimD_two, (Plane.Src.thermal_row α).2, hϕ, hη]
    change Column.Qs _ _ 1 _ * Column.Qs _ _ 1 _ = _
    rw [Column.Qs_one, Column.Qs_one]
    unfold Distinct.gFactor
    congr 1 <;> congr 1 <;> push_cast <;> ring
  rw [Finset.prod_congr rfl fun ν _ => e ν, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem first_two {lam : Fin n → ℂ} (h : ((thermal hW hw z n).frame (toBeta W lam)).Line W z) (y : ℂ) :
    colT hW hw z n 1 lam y = Plane.remS α (fun _ => 1) (fun _ => 0) 1 lam y := by
  have h1 : colT hW hw z n 1 lam y = ∏ i, pair W y (toBeta W lam i) := (h.one y).trans (vacuum_pairs _ _ y)
  rw [h1, remS_two]
  refine Finset.prod_congr rfl fun i _ => ?_
  have e : W.s W.η * toBeta W lam i = lam i/2 := by unfold toBeta; field_simp
  change Distinct.phi W ((W.η + W.s W.η * toBeta W lam i) - y) * Distinct.phi W (-(W.η + W.s W.η * toBeta W lam i) - y) =
    Column.Qs Raw.phiH (Plane.etaP α) 1 (0 - y + (Plane.etaP α + lam i/2)) *
      Column.Qs Raw.phiH (Plane.etaP α) 1 (0 - y - (Plane.etaP α + lam i/2))
  rw [e, Column.Qs_one, Column.Qs_one, hϕ, hη]
  congr 1 <;> congr 1 <;> ring

theorem reduced_two {lam : Fin n → ℂ} (h : ((thermal hW hw z n).frame (toBeta W lam)).Line W z) {D : ℕ} (hD : 1 ≤ D) (y : ℂ) :
    colT hW hw z n D lam y = redT n (colT hW hw z n) D lam y * Plane.remS α (fun _ => 1) (fun _ => 0) D lam y := by
  unfold redT
  split_ifs with h1
  · subst h1; rw [one_mul]; exact first_two hW hw z hη hϕ h y
  · rw [remS_two, show 2 - D = 0 by omega, Finset.prod_eq_one fun ν _ => by
      unfold Column.two; rw [Column.Qs_zero, Column.Qs_zero, one_mul], mul_one]

omit hη hϕ in
theorem entire_two (lam : Fin n → ℂ) (D : ℕ) : Differentiable ℂ (redT n (colT hW hw z n) D lam) := by
  have : Differentiable ℂ (colT hW hw z n D lam) := fun y =>
    (((thermal hW hw z n).frame (toBeta _ lam)).analytic _ z D y).differentiableAt
  unfold redT
  split_ifs with h1
  · exact differentiable_const _
  · exact this

theorem vacuum_two (D : ℕ) (y : ℂ) : colT hW hw z n D 0 y = TBA.chi z D *
    ∏ ν : Fin n, Column.Qs Raw.phiH (Plane.etaP α) (Plane.Src.dimD α ((fun _ => 1) ν) - 1)
      (((fun _ => (0:ℝ)) ν : ℝ) + Plane.phD α ((fun _ => 1) ν) * Complex.I - y + D * Plane.etaP α) *
    Column.Qs Raw.phiH (Plane.etaP α) (Plane.Src.dimD α ((fun _ => 1) ν) - 1)
      (((fun _ => (0:ℝ)) ν : ℝ) + Plane.phD α ((fun _ => 1) ν) * Complex.I - y - D * Plane.etaP α) := by
  have h1 : colT hW hw z n D 0 y = _ := (congrArg ((thermal hW hw z n).q D y) (toBeta_zero n)).trans (q_vacuum hW hw z n D y)
  rw [h1, trace_chi, mul_comm, vac_two hη hϕ]

end General

theorem degree_two {t : ℝ} (hW : Physical (Q.hyperbolic t)) (hw : (Q.hyperbolic t).s (Q.hyperbolic t).η ≠ 0) (z : ℝ) (n : ℕ)
    {U : Set (Fin n → ℂ)} (h0 : (0 : Fin n → ℂ) ∈ U)
    (h1 : ∀ lam ∈ U, ((thermal hW hw z n).frame (toBeta (Q.hyperbolic t) lam)).Line (Q.hyperbolic t) z) {D : ℕ} (hD : 1 ≤ D) :
    ∃ C : ℤ → (Fin n → ℂ) → ℂ, (∀ m, ContinuousAt (C m) 0) ∧ ∀ lam ∈ U, C (2*n:ℕ) lam = C (2*n:ℕ) 0 ∧
      C (-(2*n:ℕ)) lam = C (-(2*n:ℕ)) 0 ∧
      ∀ y, colT hW hw z n D lam y = ∑ m ∈ Finset.Icc (-(2*n:ℕ):ℤ) (2*n:ℕ), C m lam * Complex.exp (m*y/2) := by
  obtain ⟨m, rfl⟩ : ∃ m, D = m+1 := ⟨D-1, by omega⟩
  have c1 : ∀ i, ContinuousAt (fun l : Fin n → ℂ => shift (Q.hyperbolic t) (toBeta (Q.hyperbolic t) l) i) 0 := fun i => by
    have h1 := (shift_analytic (Q.hyperbolic t) (toBeta (Q.hyperbolic t) (0 : Fin n → ℂ)) i).continuousAt
    exact ContinuousAt.comp (g := fun b => shift (Q.hyperbolic t) b i) (f := fun l : Fin n → ℂ => toBeta (Q.hyperbolic t) l) h1
      (toBeta_analytic n 0).continuousAt
  have c2 : ∀ u, ContinuousAt (fun l : Fin n → ℂ => (thermal hW hw z n).w (toBeta (Q.hyperbolic t) l) u) 0 := fun u => by
    have h1 : ContinuousAt (fun b => (thermal hW hw z n).w b u) (toBeta (Q.hyperbolic t) (0 : Fin n → ℂ)) := by
      rw [toBeta_zero]; exact ((thermal hW hw z n).analytic u).continuousAt
    exact ContinuousAt.comp (g := fun b => (thermal hW hw z n).w b u) (f := fun l : Fin n → ℂ => toBeta (Q.hyperbolic t) l) h1
      (toBeta_analytic n 0).continuousAt
  obtain ⟨κ, κ', C, d1, d2, d3, d4, d5⟩ := column_lau (t := t) (z := z) c1 c2 m (pairs n) (thermal hW hw z n).x
  rw [pairs_length] at d2 d3 d4 d5
  have hsum : ∀ l : Fin n → ℂ, ((pairs n).map (shift (Q.hyperbolic t) (toBeta (Q.hyperbolic t) l))).sum = 0 := fun l =>
    shift_sum_zero _ _
  have hx : ∀ lam ∈ U, (thermal hW hw z n).w (toBeta (Q.hyperbolic t) lam) (thermal hW hw z n).x = 1 := fun lam hl =>
    (h1 lam hl).normalized
  refine ⟨C, d1, fun lam hl => ⟨?_, ?_, fun y => ?_⟩⟩
  · rw [d3, d3]; beta_reduce; rw [hsum, hsum, hx _ hl, hx _ h0]
  · rw [d4, d4]; beta_reduce; rw [hsum, hsum, hx _ hl, hx _ h0]
  · exact (Frame.succ _ _ z m y).trans (d5 lam y)

theorem period_two {t : ℝ} (hW : Physical (Q.hyperbolic t)) (hw : (Q.hyperbolic t).s (Q.hyperbolic t).η ≠ 0) (z : ℝ) (n D : ℕ)
    (lam : Fin n → ℂ) (y : ℂ) : colT hW hw z n D lam (y + 2 * π * Complex.I) = colT hW hw z n D lam y := by
  match D with
  | 0 => exact (congrFun (Branch.zero _ _) _).trans (congrFun (Branch.zero _ _) _).symm
  | m+1 =>
    have e : ∀ y, colT hW hw z n (m+1) lam y = _ := fun y => Frame.succ _ (Q.hyperbolic t) z m y
    rw [e, e]
    have := column_flip (W := Q.hyperbolic t) (c := π * Complex.I) sinh_flip z
      (shift (Q.hyperbolic t) (toBeta (Q.hyperbolic t) lam)) (pairs n) m y
      ((thermal hW hw z n).w (toBeta (Q.hyperbolic t) lam)) (thermal hW hw z n).x
    rw [pairs_length, pow_mul, neg_one_sq, one_pow, one_mul, ← mul_assoc] at this
    exact this

/-- **(3.20)-(3.23), (4.29) at a rational angle** α = p/s for n temperature pairs and all real z: all fields of `Plane.FusionP`
for the actual column. -/
theorem fusionP (a : Angle) {α : ℝ} {J : ℕ} (hs : Plane.Src.dimD α J = a.s) (ht : a.t = π * α) (z : ℝ) (n : ℕ) :
    ∃ U : Set (Fin n → ℂ), Plane.FusionP α J a.p z (fun _ : Fin n => 1) (fun _ => 0) U
      (colT (Physical.sinh a.t) a.nonzero z n) (redT n (colT (Physical.sinh a.t) a.nonzero z n)) := by
  have hη : Plane.etaP α = (Q.hyperbolic a.t).η := by
    change ((π*α:ℝ):ℂ) * Complex.I = Complex.I * (a.t:ℂ)
    rw [ht]; ring
  have hϕ : Raw.phiH = Distinct.phi (Q.hyperbolic a.t) := rfl
  obtain ⟨ρ, hρ, M, hM, h⟩ := good_ball (Physical.sinh a.t) a.nonzero z n
  have hs' : Tendsto (fun l : Fin n → ℂ => toBeta (Q.hyperbolic a.t) l) (𝓝 0) (𝓝 0) := by
    have := (toBeta_analytic (W := Q.hyperbolic a.t) n 0).continuousAt.tendsto; rwa [toBeta_zero] at this
  have hc := hs'.eventually (a.closure z n)
  set U : Set (Fin n → ℂ) := Metric.ball 0 ρ ∩ {l | ∀ v, 1 ≤ v → v < a.s → ∀ y,
      (a.branch z n).q (a.s+v) y (toBeta (Q.hyperbolic a.t) l) = (a.branch z n).q (a.s-v) y (toBeta (Q.hyperbolic a.t) l) +
        2*(-1:ℂ)^(a.p*n)*Complex.cosh ((a.s:ℂ)*z/2) * (a.branch z n).q v (y+a.s*a.η) (toBeta (Q.hyperbolic a.t) l)}
  refine ⟨U, ⟨inter_mem (Metric.ball_mem_nhds 0 hρ) hc, fun lam hl y => first_two _ _ z hη hϕ (h lam hl.1).1 y,
      fun lam hl D hD y => ?_, fun lam hl y => ?_, fun lam hl y => period_two _ _ z n 2 lam y,
      fun lam hl D hD y => reduced_two _ _ z hη hϕ (h lam hl.1).1 hD y, fun lam hl D hD => entire_two _ _ z lam D,
      fun D hD y => vacuum_two _ _ z hη hϕ D y, fun D hD => ?_⟩⟩
  · rw [hη]
    exact fusion_one (h lam hl.1).1 (Physical.sinh a.t) a.nonzero D (by omega) y
  · have h1 := hl.2 1 le_rfl a.denom y
    have e1 : ((Real.cosh ((a.s:ℝ) * z / 2) : ℝ) : ℂ) = Complex.cosh ((a.s:ℂ)*z/2) := by rw [Complex.ofReal_cosh]; push_cast; rfl
    unfold Plane.epsS
    rw [downS_one, hs, e1, hη]
    exact h1
  · rw [downS_one]
    have h0 := hc.self_of_nhds
    exact degree_two (Physical.sinh a.t) a.nonzero z n (U := U) ⟨Metric.mem_ball_self hρ, h0⟩ (fun lam hl => (h lam hl.1).1) hD

/-! ### The function Λ -/

open Distinct.ColumnTrace.Charge.Grid.Cumulant (leading)

theorem den_two {W : Q.Weights} {α : ℝ} (hη : Plane.etaP α = W.η) (hϕ : Raw.phiH = Distinct.phi W) (n : ℕ) :
    (∏ ν : Fin n, Raw.phiH (((fun _ => (0:ℝ)) ν : ℝ) + Plane.phD α ((fun _ => 1) ν) * Complex.I +
        Plane.Src.dimD α ((fun _ => 1) ν) * Plane.etaP α) *
      Raw.phiH (((fun _ => (0:ℝ)) ν : ℝ) + Plane.phD α ((fun _ => 1) ν) * Complex.I -
        Plane.Src.dimD α ((fun _ => 1) ν) * Plane.etaP α)) = Distinct.gFactor W 2 0 ^ n := by
  have h3 : ∀ ν : Fin n, Raw.phiH (((fun _ => (0:ℝ)) ν : ℝ) + Plane.phD α ((fun _ => 1) ν) * Complex.I +
        Plane.Src.dimD α ((fun _ => 1) ν) * Plane.etaP α) *
      Raw.phiH (((fun _ => (0:ℝ)) ν : ℝ) + Plane.phD α ((fun _ => 1) ν) * Complex.I -
        Plane.Src.dimD α ((fun _ => 1) ν) * Plane.etaP α) = Distinct.gFactor W 2 0 := fun ν => by
    beta_reduce
    rw [dimD_two, (Plane.Src.thermal_row α).2, hη, hϕ]
    unfold Distinct.gFactor
    congr 1 <;> congr 1 <;> push_cast <;> ring
  rw [Finset.prod_congr rfl fun ν _ => h3 ν, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The function Λ of `Plane.LamP` at λ_i = 2𝗌(η)β_i, for any weight with 𝗌 = sinh and η = πα i. -/
theorem LamP_general {W : Q.Weights} (hW : Physical W) (hw : W.s W.η ≠ 0) (z : ℝ) (n : ℕ) {α : ℝ} (hη : Plane.etaP α = W.η)
    (hϕ : Raw.phiH = Distinct.phi W) (β : Fin n → ℂ) :
    Plane.LamP α (fun _ => 1) (fun _ => 0) (redT n (colT hW hw z n)) (fun i => 2 * W.s W.η * β i) = leading hW hw z n β := by
  have e : toBeta W (fun i => 2 * W.s W.η * β i) = β := by
    funext i; unfold toBeta; field_simp
  have h2 : redT n (colT hW hw z n) 2 (fun i => 2 * W.s W.η * β i) 0 = (thermal hW hw z n).q 2 0 β := by
    change (thermal hW hw z n).q 2 0 (toBeta W fun i => 2 * W.s W.η * β i) = _
    rw [e]
  unfold Plane.LamP leading
  rw [h2, den_two hη hϕ, div_eq_inv_mul, inv_pow]

/-- **The function Λ of (3.18) for Δ = cos πα** as defined in `Plane.LamP`, at λ_i = 2i sin(πα)β_i, is the eigenvalue
`leading`. -/
theorem LamP_leading {t : ℝ} (hW : Physical (Q.hyperbolic t)) (hw : (Q.hyperbolic t).s (Q.hyperbolic t).η ≠ 0) (z : ℝ) (n : ℕ)
    {α : ℝ} (ht : t = π * α) (β : Fin n → ℂ) :
    Plane.LamP α (fun _ => 1) (fun _ => 0) (redT n (colT hW hw z n)) (fun i => 2 * Complex.I * Real.sin (π*α) * β i) =
      leading hW hw z n β := by
  have hη : Plane.etaP α = (Q.hyperbolic t).η := by
    change ((π*α:ℝ):ℂ) * Complex.I = Complex.I * (t:ℂ)
    rw [ht]; ring
  have hs : (Q.hyperbolic t).s (Q.hyperbolic t).η = Complex.I * Real.sin (π*α) := by
    change Complex.sinh (Complex.I * t) = _
    rw [mul_comm, Complex.sinh_mul_I, ← Complex.ofReal_sin, ht, mul_comm]
  rw [← LamP_general hW hw z n hη rfl β]
  congr 1
  funext i
  rw [hs]; ring

/-- The coprime integers of a complete table. -/
theorem angle_of {α : ℝ} {N p : ℕ} (hC : Plane.Complete α N) (hp : Plane.Src.dimD α N * α = p) :
    ∃ a : Angle, a.p = p ∧ a.s = Plane.Src.dimD α N ∧ a.t = π * α := by
  obtain ⟨-, p', h1, h2, -⟩ := hC.rational
  have h3 : 2 ≤ Plane.Src.dimD α N := Plane.Src.dimD_mono (α := α) le_rfl hC.one_le
  have hs : (0:ℝ) < Plane.Src.dimD α N := by exact_mod_cast (by omega : 0 < Plane.Src.dimD α N)
  have h4 : p' = p := by
    have h5 : Plane.Src.dimD α N * α = p' := by
      have h6 : α = p' / (Plane.Src.dimD α N : ℕ) := h1
      nth_rw 2 [h6]; field_simp
    have : (p' : ℝ) = p := h5.symm.trans hp
    exact_mod_cast this
  subst h4
  refine ⟨⟨p, Plane.Src.dimD α N, by omega, Nat.isCoprime_iff_coprime.1 h2⟩, rfl, rfl, ?_⟩
  change (p:ℝ) * π / Plane.Src.dimD α N = _
  rw [← hp]; field_simp

end Rational

#print axioms fusionP
#print axioms LamP_leading
#print axioms angle_of
end XXZ.AnnalsGibbs.TBA.Bridge
end
