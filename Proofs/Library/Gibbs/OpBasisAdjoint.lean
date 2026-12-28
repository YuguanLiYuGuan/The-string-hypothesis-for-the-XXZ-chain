import AnnalsGibbs.OpBasisSwap
import AnnalsGibbs.ActionAdjoint

/-! The homogeneous open chain. The three parameters η, p and q
are imaginary. No assumption on zeros of the transfer matrix is needed. -/
noncomputable section
open Matrix Complex Filter
open scoped Topology ComplexConjugate
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Open
variable {L : ℕ} {l : List (Fin L)} {η p q : ℂ}

theorem b_conj (hp : conj p = -p) (u : ℂ) : star (b p u) = b p (-conj u) := by
  simp only [b,← starRingEnd_apply,map_add,map_mul,hp,← cosh_conj,← sinh_conj,
    cosh_neg,sinh_neg,neg_mul,mul_neg]

set_option maxHeartbeats 1600000 in
theorem adjoint_off (hl : l.Nodup) (he : conj η = -η)
    (hp : conj p = -p) (hq : conj q = -q) (u : ℂ) (hr : r η u ≠ 0) :
    (tau l η 0 p q (conj u - η))ᴴ = tau l η 0 p q u := by
  have ha : -conj (conj u - η + η) = -u := by simp
  have hb : -conj (-(conj u - η) - η) = u := by
    rw [map_sub,map_neg,map_sub,starRingEnd_self_apply,he]
    ring
  have hc : -conj (conj u - η) = -u-η := by
    rw [map_sub,starRingEnd_self_apply,he]
    ring
  have hd : -conj (-(conj u - η)) = u+η := by
    rw [map_neg,map_sub,starRingEnd_self_apply,he]
    ring
  apply smul_right_injective _ hr
  apply Eq.trans _ (swap_rows hl η 0 p q u).symm
  dsimp only [tau,A,D]
  rw [(diagonal η 0 q (conj u - η) l).1,(diagonal η 0 q (conj u - η) l).2]
  simp only [conjTranspose_add,conjTranspose_smul,conjTranspose_mul,
    b_conj hp,b_conj hq,ha,hb,hc,hd,back,neg_zero,row_adjoint hl he,
    row_adjoint (List.nodup_reverse.mpr hl) he,ABA.sign,ite_true,Bool.not_true,
    Bool.not_false,Bool.false_eq_true,Bool.true_eq_false,ite_false,one_smul,neg_smul,
    neg_mul,mul_neg,neg_neg]
  ac_rfl

theorem tau_adjoint (hl : l.Nodup) (he : conj η = -η)
    (hp : conj p = -p) (hq : conj q = -q) (u : ℂ) :
    (tau l η 0 p q (conj u - η))ᴴ = tau l η 0 p q u := by
  have h : Continuous (tau l η 0 p q) :=
    continuous_iff_continuousAt.mpr fun v => tau_continuous 0 p q v l η
  have hc : Continuous (fun x : ℂ => u+x) := continuous_const.add continuous_id
  have hd : Continuous (fun x : ℂ => conj (u+x)-η) := by fun_prop
  have hh : ∀ᶠ x in 𝓝[≠] (0 : ℂ), r η (u+x) ≠ 0 := by
    filter_upwards [avoid2 (u+u+η+η)] with x hx
    unfold r
    rwa [show u+x+(u+x)+η+η = u+u+η+η+(x+x) by ring]
  have k := tendsto_nhds_unique_of_eventuallyEq
    ((h.comp hd).matrix_conjTranspose.continuousWithinAt (x := 0) (s := ({0} : Set ℂ)ᶜ))
    ((h.comp hc).continuousWithinAt (x := 0) (s := ({0} : Set ℂ)ᶜ))
    (hh.mono fun x hx => adjoint_off hl he hp hq (u+x) hx)
  simpa only [Function.comp_apply,add_zero] using k

theorem adjoint (hl : l.Nodup) (he : conj η = -η)
    (hp : conj p = -p) (hq : conj q = -q) (N : ℕ) (u : ℂ) :
    (transfer N l η 0 p q (conj u - η))ᴴ = transfer N l η 0 p q u := by
  rw [transfer,conjTranspose_submatrix,tau_adjoint hl he hp hq]
  rfl

#print axioms b_conj
#print axioms adjoint_off
#print axioms tau_adjoint
#print axioms adjoint
end XXZ.AnnalsGibbs.Q.Generic.ABA.Open
end
