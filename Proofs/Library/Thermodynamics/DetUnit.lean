import XXZ.PhaseFourDetPivots

/-! Step 65 (4) away from the exceptional real points. Passing to a
common eigenvector in the kernel proves invertibility of det B on
the spin space even at defective transfer parameters. Hence the
actual det G has the order of the Jacobian norm. -/
noncomputable section
open Polynomial Complex Filter Matrix Finset
open scoped Topology
namespace XXZ.Step65.Det
open Step33 Step37 Step37.FcWronskian Step61.Site Step61.Fixed.Comparison Step60.Fusion

variable {n : ℕ} {α : ℂ} {M N : ℂ → FcMat n}

namespace Pivots

theorem operators (h : Pivots n α) :
    ∃ M N : ℂ → FcMat n, AtCenter α bdet M ∧ AtCenter α jdet N := by
  obtain ⟨A,hA⟩ := h.coordinates
  have hw (j : Index n) : EvalAt α 0 (fun p => p.w j) ((0 : Index n → ℂ) j) :=
    ⟨A j,hA j,by rw [mulVec_zero,smul_zero]⟩
  obtain ⟨M,hm,-⟩ := EvalAt.eval_B hw
  obtain ⟨N,hn,-⟩ := EvalAt.jacobian hw
  exact ⟨M,N,hm,hn⟩

theorem unit_B (h : Pivots n α) (hm : AtCenter α bdet M) : (M α).det ≠ 0 := by
  intro he
  obtain ⟨A,hA⟩ := h.coordinates
  obtain ⟨v,w,hv,h0,hw⟩ := hm.kernel he (F:=fun j p => p.w j) hA
  have hz : EvalAt α v bdet 0 := ⟨M,hm,by rw [h0,zero_smul]⟩
  exact EvalAt.unit hw hv h.sinh_ne ((EvalAt.eval_B hw).eq hz hv)

theorem order_B (h : Pivots n α) (hm : RealAction bdet M) :
    meromorphicOrderAt (fun z => (M z).det) α = 0 := by
  obtain ⟨A,_,ha,-⟩ := h.operators
  have he : (fun z => (M z).det) =ᶠ[𝓝[≠] α] (fun z => (A z).det) :=
    (hm.unique ha.1 α).mono fun _ hz => congrArg Matrix.det hz
  have hc := Step22.analytic_det ha.2
  rw [meromorphicOrderAt_congr he,←WithTop.coe_zero,meromorphicOrderAt_eq_int_iff hc.meromorphicAt]
  exact ⟨_,hc,h.unit_B ha,by simp⟩

theorem order_J (h : Pivots n α) (hn : RealAction jdet N) :
    meromorphicOrderAt (fun z => (N z).det) α =
      (((poly n).rootMultiplicity (2*cosh α) : ℤ) : WithTop ℤ) := by
  obtain ⟨M,_,hm,-⟩ := h.operators
  have e : value n * (fun z => (M z).det) =ᶠ[𝓝[≠] α] factor n * (fun z => (N z).det) :=
    continued hm.1 hn α
  have he := meromorphicOrderAt_congr e
  rw [meromorphicOrderAt_mul (value_analytic _ _).meromorphicAt (meromorphic_det hm.1.1 α),
    meromorphicOrderAt_mul (factor_analytic _ _).meromorphicAt (meromorphic_det hn.1 α),
    value_order n h.sinh_ne,factor_order n h.sinh_ne,h.order_B hm.1,zero_add,add_zero] at he
  exact he.symm

theorem positive_re (n : ℕ) (h : 0 < α.re) : Pivots n α := by
  refine ⟨sinh_right h,fun k hk _ => sinh_right ?_⟩
  simp only [mul_re,natCast_re,natCast_im,zero_mul,sub_zero]
  exact mul_pos (by exact_mod_cast hk) h

theorem nonreal {x : ℂ} (hx : x.im ≠ 0) :
    ∃ α, 0 < α.re ∧ x = 2*cosh α := by
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq ((x/2)^2-1) (by decide : 0<2)
  let y := x/2+w
  have he : y * (x-y) = 1 := by unfold y;linear_combination -hw
  have hy : y ≠ 0 := by intro hz;rw [hz,zero_mul] at he;exact zero_ne_one he
  have h : x = 2*cosh (log y) := by
    rw [two_cosh,exp_log hy,exp_neg,exp_log hy,←eq_inv_of_mul_eq_one_right he]
    ring
  rcases lt_trichotomy (log y).re 0 with hl|hl|hl
  · exact ⟨-log y,by rw [neg_re];linarith,by rw [cosh_neg];exact h⟩
  · apply False.elim
    apply hx
    have e : ((log y).im:ℂ)*I = log y := by
      simpa only [hl,ofReal_zero,zero_add] using (log y).re_add_im
    rw [h,←e,cosh_mul_I,←ofReal_cos]
    simp
  exact ⟨log y,hl,h⟩

theorem at_nonreal (n : ℕ) {x : ℂ} (hx : x.im ≠ 0) :
    ∃ (α : ℂ) (A : Index n → ℂ → FcMat n) (M N : ℂ → FcMat n), x = 2*cosh α ∧
      (∀ j, AtCenter α (fun p => p.w j) (A j)) ∧
      AtCenter α bdet M ∧ AtCenter α jdet N ∧ (M α).det ≠ 0 ∧
      meromorphicOrderAt (fun z => (N z).det) α = (((poly n).rootMultiplicity x : ℤ) : WithTop ℤ) := by
  obtain ⟨α,ha,hx⟩ := nonreal hx
  have h := positive_re n ha
  obtain ⟨A,hA⟩ := h.coordinates
  obtain ⟨M,N,hm,hn⟩ := h.operators
  exact ⟨α,A,M,N,hx,hA,hm,hn,h.unit_B hm,by rw [hx];exact h.order_J hn.1⟩

end Pivots
end XXZ.Step65.Det
