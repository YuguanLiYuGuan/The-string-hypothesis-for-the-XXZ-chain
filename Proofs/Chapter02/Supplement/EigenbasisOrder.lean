import AFBPaper

/-! Proposition 2.3, open ends. In paper order b is g₊ and d is g₋.
Selection uses the opposite list and takes d first. Crossing fixes the
frame and polynomial coefficients. The eigenvalue changes its argument. -/
noncomputable section
namespace XXZ.Annals55.BetheFrame.AFL
open Complex Filter Matrix
open AnnalsGibbs AnnalsGibbs.Q.Generic AnnalsGibbs.Q.Generic.ABA
open AnnalsGibbs.Inversion.Reorder.Fusion
open Selection (Frame Values Coeff normalize Nonresonant)
open scoped Topology Real
set_option maxHeartbeats 1200000

variable {L M p s : ℕ} {t b d : ℝ} {V : Frame L M} {f : Values L M} {q : Coeff L M}

def crossed (t : ℝ) (f : Values L M) : Values L M := fun i u => f i (-u-I*t)

theorem multiplier_swap (t b d : ℝ) (u : ℂ) (s : ℕ) :
    (Ends.mk t b d).r u s = (Ends.mk t d b).r u s := by
  have h : Q.ends sinh cosh (I*t) b d = Q.ends sinh cosh (I*t) d b :=
    funext fun _ => mul_comm _ _
  simp only [Ends.r, Ends.B, Ends.η, Ends.u, h]

theorem nonresonant_swap (L p s : ℕ) (t b d : ℝ) :
    Nonresonant false L p s t b d ↔ Nonresonant false L p s t d b := by
  simp only [Nonresonant, Bool.false_eq_true, ite_false, multiplier_swap t b d]

theorem joint_order (hf : Selection.Fixed false L M t d b V f q) :
    Hom false (Energy.chain L) 1 t b d V (crossed t f) q :=
  paper_hom (hom_one.mpr hf)

theorem transfer_analytic (hn : sinh (I*t) ≠ 0) (b d : ℝ) (u : ℂ) (i j : Sector L M) :
    AnalyticAt ℝ (fun r => transfer false M (Energy.chain L) 1 0 r b d u i j) t := by
  let y : ℝ → Open.Parameters L :=
    fun x => (I*x,0,Open.ratio x b,Open.ratio x d)
  have hη : AnalyticAt ℝ (fun x : ℝ => I * (x : ℂ)) t :=
    analyticAt_const.mul (Complex.ofRealCLM.analyticAt _)
  have hy : AnalyticAt ℝ y t :=
    hη.prod (analyticAt_const.prod
      ((Open.ratio_analytic (a:=id) (g:=fun _ => b) analyticAt_id analyticAt_const hn).prod
        (Open.ratio_analytic (a:=id) (g:=fun _ => d) analyticAt_id analyticAt_const hn)))
  have he : AnalyticAt ℂ (fun z : Open.Parameters L =>
      Open.transfer M (Energy.chain L) z.1 z.2.1 z.2.2.1 z.2.2.2 u i j) (y t) :=
    Open.analytic_transfer analyticAt_fst (Open.shifts (y t)) (Open.ratio_plus (y t))
      (Open.ratio_minus (y t)) M (Energy.chain L) u i j
  simp only [transfer,Bool.false_eq_true,ite_false,SiteAdjoint.Scale.op_scale one_ne_zero,
    inv_one,one_mul,one_smul,one_pow,mul_one,Limit.ratio,s_one]
  exact he.restrictScalars.comp hy

/-- A branch for the actual descending chain. The same coefficient of each
column remains equal to one on the common neighbourhood of t. -/
def AtAngle (t b d : ℝ) (V : Frame L M) (f : Values L M) (q : Coeff L M) : Prop :=
  ∃ (B : ℝ → Frame L M) (w : ℝ → Values L M) (c : ℝ → Coeff L M)
      (j : Sector L M → Fin (M+1)),
    B t = V ∧ w t = f ∧ c t = q ∧
    ∀ᶠ r in 𝓝 t, Hom false (Energy.chain L) 1 r b d (B r) (w r) (c r) ∧
      ∀ i, (∀ k, AnalyticAt ℝ (fun x => B x i k) r) ∧
        (∀ u, AnalyticAt ℝ (fun x => w x i u) r) ∧
        AnalyticAt ℝ (fun x => c x i) r ∧ c r i (j i) = 1

theorem angle_order (hn : sinh (I*t) ≠ 0)
    (h : Selection.AtAngle false L M t d b V f q) :
    AtAngle t b d V (crossed t f) q := by
  obtain ⟨B,w,c,j,rfl,rfl,rfl,hB,hc⟩ := h
  have hs : ∀ᶠ r : ℝ in 𝓝 t, sinh (I*r) ≠ 0 :=
    (show Continuous (fun r : ℝ => sinh (I*r)) by fun_prop).continuousAt.eventually_ne hn
  refine ⟨B,fun r => crossed r (w r),c,j,rfl,rfl,rfl,?_⟩
  filter_upwards [hs,hB,hc,eventually_eventually_nhds.mpr hc] with r hr hb hq he
  refine ⟨joint_order hq.1,fun i => ⟨(hb i).2.2,fun u => ?_,hq.2 i⟩⟩
  have ha := Selection.expectation_analytic (v:=fun x => B x i)
    (A:=fun x => transfer false M (Energy.chain L) 1 0 x b d u)
    (transfer_analytic hr b d u) (hb i).2.2
  refine ha.congr ?_
  filter_upwards [he] with x hx
  exact Selection.expectation_eq ((B x).orthonormal.1 i) ((joint_order hx.1 i).1 u)

#print axioms multiplier_swap
#print axioms nonresonant_swap
#print axioms joint_order
#print axioms angle_order
end XXZ.Annals55.BetheFrame.AFL
end
