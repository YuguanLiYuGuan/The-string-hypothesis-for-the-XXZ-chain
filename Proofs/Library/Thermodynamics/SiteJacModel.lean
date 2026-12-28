import XXZ.PhaseFourSiteJacApprox
import XXZ.PhaseFourDetFixedEntry
import XXZ.PhaseFourMinorModel
import XXZ.PhaseFourDetGramBridge

/-! Step 70, §4.1. The small matrix error and the two polynomial
bounds used by Coordinates.model are consequences of the original
coefficient Jacobian, the moved-root estimates, the pair separations,
and the ideal scattering formula. -/
noncomputable section
open Matrix Polynomial Finset Real Set
namespace XXZ.Step70.Volume.Window.Arrangement
open Step68.Shift Step37.FcWronskian Step65.Det
variable {n q b p a N : ℕ} {w : Window n q b p a}
  {I T : Type} [DecidableEq I] [Fintype I] {d : I → ℕ} {A : w.Arrangement d}
  {l B K ε D : ℝ} {t φ : I → ℂ} {M : Matrix (Fin (2*q)) (Fin (2*q)) ℂ}

def movementCost (N q b : ℕ) (K : ℝ) :=
  2*rowCost N q b K + (rowCost N q b K+q*(2*rowCost N q b K))

def shiftCost (N q b : ℕ) (K : ℝ) := 4*(2+rowCost N q b K)+q*(q*(2*displacementCost K))

theorem blocks {G : Matrix I I ℂ}
    (h : w.Acts N M) (hn : Nonzero w) (r : w.Strip l B K) (s : A.Shifted K)
    (c : A.Close t φ D) (hd : 0 ≤ D) (hd' : 4*D ≤ 1) (hs : 8*K^2*D ≤ 1)
    (he : shiftCost N q b K*D ≤ ε)
    (hf : ∀ i j, i≠j →
      (∀ x y e, z w.η (ideal w.η (t i) (φ i) (d i) x) e -
        base (ideal w.η (t j) (φ j) (d j) y) ≠ 0) →
      G i j=double w.η (t i) (t j) (φ i) (φ j) (d i) (d j)) :
    Entry (A.moveBlock M) (movementCost N q b K) ∧
    Entry (A.phaseGap M) (movementCost N q b K) ∧
    Entry (blockTriangular d (A.phaseDiag N G) (A.phaseGap M) (A.moveBlock M) +
      centreInsert d (Edge d) G - A.adjust*M*A.write) ε := by
  have hk := zero_le_one.trans r.one
  have hr : 0 ≤ rowCost N q b K := by unfold rowCost;positivity
  have hp : 0 ≤ displacementCost K := by unfold displacementCost;positivity
  have h₀ : 0 ≤ ε := le_trans (by unfold shiftCost;positivity) he
  have h₂ : 2*D ≤ 1 := by linarith only [hd,hd']
  have hc (i j : I) (hij : i≠j) : ‖G i j-A.interaction i j‖ ≤ ε := by
    rw [hf i j hij (fun x y e => (c.part r s h₂ hs hij x y e).1)]
    have hq (i : I) : (d i:ℝ) ≤ q := by
      have hi : Function.Injective (fun j => A.member (Sigma.mk i j)) :=
        A.member.injective.comp sigma_mk_injective
      exact_mod_cast (show d i ≤ q by simpa using Fintype.card_le_of_injective _ hi)
    apply (c.double_other r s h₂ hs hd hij).trans
    apply le_trans _ he
    rw [shiftCost,add_mul]
    apply le_trans _ (le_add_of_nonneg_left (by positivity))
    exact (mul_le_mul (hq i) (mul_le_mul_of_nonneg_right (hq j)
      (by positivity : 0 ≤ 2*(displacementCost K*D))) (by positivity)
      (by positivity)).trans_eq (by ring)
  have hg (g : Edge d) : ‖w.γ (A.edge g)‖ ≤ 1 ∧
      ‖w.γ (A.edge g)‖*(2+rowCost N q b K) ≤ ε := by
    refine ⟨(c.gap g).trans hd', (mul_le_mul_of_nonneg_right (c.gap g) (by positivity)).trans ?_⟩
    apply le_trans _ he
    rw [shiftCost,add_mul]
    exact le_trans (le_of_eq (by ring)) (le_add_of_nonneg_right (by positivity))
  obtain ⟨hz,hL,hE⟩ := A.transformed h hn r s h₀ hc hg
  exact ⟨hz.weaken (le_add_of_nonneg_right (by positivity)),
    hL.weaken (le_add_of_nonneg_left (by positivity)),hE⟩

theorem site_rows {x : Step37.FcWronskian.Index n → ℂ}
    (h : w.Regular l B K) (hQ : Q n x=w.Q₀*block w.v)
    (hT : Step37.FcWronskian.T n x=w.T) (hx : site n (Complex.cosh w.η) x=X^(2*n)) :
    w.Equations ∧ Nonzero w ∧
      w.Acts n (w.targetMatrix*J (Complex.cosh w.η) x*w.sourceMatrix) := by
  have hE := (w.site_evaluation h.angle_ne).equal hQ hT (mapCoeff_zero hx)
  exact ⟨hE,fun i e => right_ne_zero_of_mul ((hE i e).symm.trans_ne (cvals_nonzero h.center_ne i e)),
    jacobian_acts h hQ hT hx⟩

end XXZ.Step70.Volume.Window.Arrangement
end

/-! Finite application to the volume comparison. No lower bound on
the determinant of the selected block is required. -/
noncomputable section
open Matrix Polynomial Real Set
namespace XXZ.Step70.Volume.Window.Arrangement
open Step68.Shift Step37.FcWronskian Step65.Det
variable {n q b p a : ℕ} {w : Window n q b p a} {g : Fin q → ℝ}
  {I T : Type} [DecidableEq I] [Fintype I] {d : I → ℕ} {A : w.Arrangement d}
  {l H B B₀ C P K δ D R ρ : ℝ} {t φ : I → ℂ} {S : Set ℂ}
  {x : Step37.FcWronskian.Index n → ℂ}

theorem model
    (h : w.Regular l H (poly B₀ n)) (hQ : Q n x=w.Q₀*block w.v)
    (hT : Step37.FcWronskian.T n x=w.T) (hx : site n (Complex.cosh w.η) x=X^(2*n))
    (s : A.Shifted (poly B₀ n)) (c : A.Close t φ D)
    (hd : 0 ≤ D) (hd' : 4*D ≤ 1) (hs : 8*(poly B₀ n)^2*D ≤ 1)
    (he : shiftCost n q b (poly B₀ n)*D ≤ 1/(16*(n:ℝ)^2*poly P n))
    (hW : w.Weights g R) (hR : 7*R ≤ C) (h₀ : 195*B₀ ≤ B)
    (hJ : Entry (J (Complex.cosh w.η) x) (price C n * price C n))
    {Y : Matrix (Fin (n+n)) (Fin (n+n)) ℂ}
    (hi : J (Complex.cosh w.η) x * Y = 1) (hY : Entry Y (price C n * price C n))
    (hm : compressedBound n q b (poly B₀ n) ≤ poly B n*poly B n)
    (v : Scatter I T S δ K)
    (hf : ∀ i j, i≠j →
      (∀ x y e, z w.η (ideal w.η (t i) (φ i) (d i) x) e -
        base (ideal w.η (t j) (φ j) (d j) y) ≠ 0) →
      v.mat i j=double w.η (t i) (t j) (φ i) (φ j) (d i) (d j))
    (hρ : 0 < ρ) (hL : ∀ i, ρ ≤ ‖A.slope n i-v.mat i i‖)
    (hmove : movementCost n q b (poly B₀ n) ≤ (poly B₀ n)^7)
    (ht : triBound d (Edge d) ρ ((poly B₀ n)^7) ≤ poly P n)
    (hS : IsCompact S) (hδ : 0 < δ) (hK : 0 ≤ K)
    (ha : 0 ≤ P) (hC : 1 ≤ B) (h₁ : 1 ≤ log n)
    (hlog : ((v.indices.card * complexity S δ hS hδ : ℕ):ℝ)*
      ((P+3)/log 2+1) ≤ log n)
    (hk : 16*(v.indices.card*(2*(K/δ))) ≤ n)
    (hw : 2*(q:ℝ) ≤ poly B n) (hq : 2*(q:ℝ)*(K/δ) ≤ poly B n)
    (hcost : 2*(q:ℝ)*(2*q*(2*poly P n)) ≤ poly B n)
    (hsize : B*(log n)^2 ≤ 2*q) :
    Conditions n b C B (w.weight g) (J (Complex.cosh w.η) x) w.sourceMatrix w.targetMatrix := by
  obtain ⟨hE,hn,hA⟩ := site_rows h hQ hT hx
  have hg (j : Fin p) : ‖w.γ j‖ ≤ 1 := by
    obtain ⟨i,rfl⟩ := A.edge.surjective j
    exact (c.gap i).trans hd'
  have hM := (uncompressed hA hn h.toStrip s hg).weaken hm
  have hc := hW.coordinates hR (zero_le_one.trans hC) h₀ h hE hJ hi hY hM
  obtain ⟨hz,hB,he'⟩ := blocks hA hn h.toStrip s c hd hd' hs he hf
  have hr : 0 ≤ (poly B₀ n)^7 := pow_nonneg (zero_le_one.trans h.toStrip.one) _
  have hpos : 0 < (n:ℝ) := by exact_mod_cast (show 0<n from h.large)
  refine hc.model hS hδ hK d v A.changes hρ hr hL (hz.weaken hmove) (hB.weaken hmove) ht he' hpos ha hC h₁ hlog hk
    (Fintype.card_congr A.rows) ?_ ?_ ?_ ?_
  · simpa using hw
  · simpa using hq
  · simpa using hcost
  simpa using hsize

end XXZ.Step70.Volume.Window.Arrangement
end

/-! One explicit polynomial budget. K controls the strip, the
reciprocal phase derivative and all reciprocal distances except
the selected neighbour. Powers are intentionally non-optimal. -/
noncomputable section
open Real Matrix
namespace XXZ.Step70.Volume.Window.Arrangement
variable {n q b p a : ℕ} {w : Window n q b p a}
  {I : Type} [DecidableEq I] [Fintype I] {d : I → ℕ}
  {B K D r : ℝ}

theorem price_power {n : ℕ} {B : ℝ} (a : ℕ) : poly ((a:ℝ)*B) n=(poly B n)^a := by
  unfold poly
  rw [mul_assoc,Real.exp_nat_mul]

theorem sum_powers {K : ℝ} (hK : 10 ≤ K) {a b : ℕ} (h : a≤b) :
    K^a+K^b ≤ K^(b+1) := by
  have h₁ : 1 ≤ K := by linarith only [hK]
  rw [pow_succ]
  apply le_trans (add_le_add (pow_le_pow_right₀ h₁ h) (le_refl _))
  rw [←mul_two]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

theorem cost_bounds (hK : 10 ≤ K) (hq : 2*(q:ℝ) ≤ K) (hr : rowCost n q b K ≤ K^5) :
    movementCost n q b K ≤ K^7 ∧ shiftCost n q b K ≤ K^9 := by
  have h₁ : 1 ≤ K := by linarith only [hK]
  have h₂ : 0 ≤ K := by linarith only [hK]
  have ht : K ≤ K^5 := le_self_pow₀ h₁ (by decide)
  have hv : (q:ℝ) ≤ K := by linarith only [hq]
  have h₀ : 0 ≤ rowCost n q b K := by unfold rowCost;positivity
  have e₂ : 2*K ≤ K^2 := by nlinarith only [hK,h₂]
  have he : 3+2*(q:ℝ) ≤ K^2 := by linarith only [hq,hK,e₂]
  constructor
  · rw [movementCost,show 2*rowCost n q b K+(rowCost n q b K+q*(2*rowCost n q b K)) =
      (3+2*q)*rowCost n q b K by ring]
    exact (mul_le_mul he hr h₀ (by positivity)).trans_eq (by ring)
  have hd : 2*displacementCost K ≤ K^6 := by
    have h' : K^2 ≤ K^4 := pow_le_pow_right₀ h₁ (by decide)
    have hh : 24 ≤ K^2 := by nlinarith only [hK]
    unfold displacementCost
    linarith only [h',mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ K^4)]
  have hq' : q*(q*(2*displacementCost K)) ≤ K^8 :=
    (mul_le_mul hv (mul_le_mul hv hd (by unfold displacementCost;positivity) h₂)
      (by unfold displacementCost;positivity) h₂).trans_eq (by ring)
  have hw : 4*(2+rowCost n q b K) ≤ K^6 := by
    linarith only [hr,ht,hK,mul_le_mul_of_nonneg_right hK (by positivity : 0 ≤ K^5)]
  exact (add_le_add hw hq').trans (sum_powers hK (by decide))

theorem precision (hK : 10 ≤ K) (hn : 2*(n:ℝ) ≤ K)
    (hd : 0 ≤ D) (hu : D ≤ (K^34)⁻¹) (hs : shiftCost n q b K ≤ K^9) (hn' : 0 < (n:ℝ)) :
    4*D ≤ 1 ∧ 8*K^2*D ≤ 1 ∧ shiftCost n q b K*D ≤ 1/(16*(n:ℝ)^2*K^21) := by
  have h₁ : 1 ≤ K := by linarith only [hK]
  have hh : (n:ℝ) ≤ K := by linarith only [hn,hn']
  have h₀ : K^34*D ≤ 1 := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right hu (by positivity)).trans_eq (inv_mul_cancel₀ (by positivity))
  refine ⟨(mul_le_mul_of_nonneg_right ?_ hd).trans h₀,(mul_le_mul_of_nonneg_right ?_ hd).trans h₀,?_⟩
  · linarith only [hK,le_self_pow₀ h₁ (show (34:ℕ)≠0 by decide)]
  · exact (mul_le_mul_of_nonneg_right (show 8 ≤ K by linarith) (by positivity)).trans
      (by rw [←pow_succ'];exact pow_le_pow_right₀ h₁ (by decide))
  rw [le_div_iff₀ (by positivity),mul_right_comm]
  refine (mul_le_mul_of_nonneg_right ?_ hd).trans h₀
  have h₁₆ : 16 ≤ K^2 := by nlinarith only [hK]
  exact (mul_le_mul hs (mul_le_mul_of_nonneg_right (mul_le_mul h₁₆
    (pow_le_pow_left₀ (by positivity) hh 2) (by positivity) (by positivity))
    (by positivity)) (by positivity) (by positivity)).trans_eq (by ring)

end XXZ.Step70.Volume.Window.Arrangement
end

/-! Discharge the polynomial inequalities of the finite model
with a common exponent B₀. The exponent in the final error
bound B may be any number at least 195 B₀. -/
noncomputable section
open Matrix Polynomial Real Set
namespace XXZ.Step70.Volume.Window.Arrangement
open Step68.Shift Step37.FcWronskian Step65.Det
variable {n q b p a : ℕ} {w : Window n q b p a} {g : Fin q → ℝ}
  {I T : Type} [DecidableEq I] [Fintype I] {d : I → ℕ} {A : w.Arrangement d}
  {l H B B₀ C K δ D R : ℝ} {t φ : I → ℂ} {S : Set ℂ}
  {x : Step37.FcWronskian.Index n → ℂ}

theorem conditions
    (h : w.Regular l H (poly B₀ n)) (hQ : Q n x=w.Q₀*block w.v)
    (hT : Step37.FcWronskian.T n x=w.T) (hx : site n (Complex.cosh w.η) x=X^(2*n))
    (s : A.Shifted (poly B₀ n)) (c : A.Close t φ D)
    (hd : 0 ≤ D) (hu : D ≤ ((poly B₀ n)^34)⁻¹)
    (hW : w.Weights g R) (hR : 7*R ≤ C) (h₀ : 195*B₀ ≤ B)
    (hJ : Entry (J (Complex.cosh w.η) x) (price C n * price C n))
    {Y : Matrix (Fin (n+n)) (Fin (n+n)) ℂ}
    (hi : J (Complex.cosh w.η) x * Y = 1) (hY : Entry Y (price C n * price C n))
    (v : Scatter I T S δ K)
    (hf : ∀ i j, i≠j →
      (∀ x y e, z w.η (ideal w.η (t i) (φ i) (d i) x) e -
        base (ideal w.η (t j) (φ j) (d j) y) ≠ 0) →
      v.mat i j=double w.η (t i) (t j) (φ i) (φ j) (d i) (d j))
    (hL : ∀ i, (poly B₀ n)⁻¹ ≤ ‖A.slope n i-v.mat i i‖)
    (hS : IsCompact S) (hδ : 0 < δ) (hK : 0 ≤ K)
    (ha : 1 ≤ B₀) (hC : 10 ≤ poly B₀ n) (h₁ : 1 ≤ log n)
    (hlog : ((v.indices.card * complexity S δ hS hδ : ℕ):ℝ)*
      ((21*B₀+3)/log 2+1) ≤ log n)
    (hk : 16*(v.indices.card*(2*(K/δ))) ≤ n)
    (hprice : K/δ ≤ poly B₀ n)
    (hsize : B*(log n)^2 ≤ 2*q) :
    Conditions n b C B (w.weight g) (J (Complex.cosh w.η) x) w.sourceMatrix w.targetMatrix := by
  let L := poly B₀ n
  have hl : 1 ≤ L := h.toStrip.one
  have hl' := zero_lt_one.trans_le hl
  have hn : (n:ℝ) = q+b := by exact_mod_cast w.count
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0<n from h.large)
  have hN : 2*(n:ℝ) ≤ L := h.card
  have hq : 2*(q:ℝ) ≤ L := by linarith only [hN,hn,Nat.cast_nonneg (α:=ℝ) b]
  have hb : (b:ℝ) ≤ L := by linarith only [hN,hn,Nat.cast_nonneg (α:=ℝ) q,Nat.cast_nonneg (α:=ℝ) b]
  have hp : poly (21*B₀) n=L^21 := by simpa using (price_power (B:=B₀) (n:=n) 21)
  have hcost : L^24 ≤ poly B n := by
    rw [show L^24 = poly (24*B₀) n by simpa using (price_power (B:=B₀) (n:=n) 24).symm]
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [ha,h₀])
      (zero_le_one.trans h₁))
  have hh : L ≤ poly B n := (le_self_pow₀ hl (by decide)).trans hcost
  obtain ⟨hm,hs⟩ := cost_bounds hC hq (row_bound hC hN hq hb)
  obtain ⟨hd',hu',he⟩ := precision hC hN hd hu hs hn'
  rw [←hp] at he
  have ht := (triangular_power A hC hq).trans hp.ge
  have hcomp := (compressed_bound hC hN hq hb).trans
    ((pow_le_pow_right₀ hl (show 9≤24 by decide)).trans hcost)
  refine model h hQ hT hx s c hd hd' hu' he hW hR h₀ hJ hi hY
    (hcomp.trans (le_mul_of_one_le_right (hl'.le.trans hh) (hl.trans hh))) v hf
    (inv_pos.mpr hl') hL hm ht hS hδ hK (by linarith) (by linarith) h₁ hlog hk
    (hq.trans hh) ?_ ?_ hsize
  · exact (mul_le_mul hq hprice (by positivity) hl'.le).trans
      (by rw [←sq];exact (pow_le_pow_right₀ hl (by decide)).trans hcost)
  rw [hp]
  apply le_trans _ hcost
  have h₂ : 2 ≤ L := by exact le_trans (by norm_num) hC
  have hz := mul_le_mul_of_nonneg_right h₂ (pow_nonneg hl'.le 21)
  exact (mul_le_mul hq (mul_le_mul hq hz (by positivity) hl'.le)
    (by positivity) hl'.le).trans_eq (by ring)

end XXZ.Step70.Volume.Window.Arrangement
end
