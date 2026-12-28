import XXZ.Paper93BIBounds
/-! The centre Jacobian is a quotient of the derivative of the actual
homogeneous change of coordinates. No genericity assumption on f. -/
noncomputable section
open Polynomial Filter
open scoped Topology
namespace XXZ.Paper93B.Centre
open Step33 Step34 Step37 FcWronskian Step60.Fusion Step61 Step61.Orbit Step61.Chart
open Step61.Auxiliary Step61.Nearby Step61.Site Step61.Specialize
variable {n k m d : ℕ} {A B : Word n → ℂ → ℂ[X]}
    {τ : Word n → ℂ → ℂ → ℂ} {R f P : Word n → ℂ[X]}
set_option maxHeartbeats 1300000

theorem centre_analytic (x : Values k 0) : AnalyticAt ℂ (auxiliaryMap k) x :=
  Family.mv_map (v:=id) analyticAt_id _

theorem centre_regular (hm : 2 ≤ m) (hd : d.Coprime m) (hk : k*m ≤ n)
    {w : Normal n m k 0} {p : Param n m k 0} (hr : Directions d w p) :
    Function.Bijective (fderiv ℂ (auxiliaryMap k) p.2.1) := by
  classical
  obtain ⟨U,hu,hU⟩ := correction hm hd
  have hb := (Specialize.regular hm hd hk hr hu hU).1
  have hn := (Nat.le_mul_of_pos_right k (show 0 < m by omega)).trans hk
  let o := Limit.order hn (Nat.zero_le k)
  let L : Limit.Point n →L[ℂ] Values k 0 :=
    ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (R:=ℂ) (o i))
  let T : Param n m k 0 →L[ℂ] Values k 0 :=
    (ContinuousLinearMap.fst ℂ (Values k 0) (Coordinates n m k)).comp
      (ContinuousLinearMap.snd ℂ _ _)
  have he : L ∘ encodeInput w d U = auxiliaryMap k ∘ T := by
    funext x i
    change encodeInput w d U x (o i) = MvPolynomial.eval x.2.1 (center i)
    rw [← centerPolynomial_low]
    exact ite_eq_left (show eqIndex i < 2*k from (finSumFinEquiv i).isLt.trans_le (by omega))
  have ha : AnalyticAt ℂ (encodeInput w d U) p :=
    Family.encoded_at (by omega) (Nat.zero_le k) w d U analyticAt_id
  have h₁ := L.hasFDerivAt.comp p ha.differentiableAt.hasFDerivAt
  have h₂ := (centre_analytic (T p)).differentiableAt.hasFDerivAt.comp p T.hasFDerivAt
  rw [he] at h₁
  have he' := h₁.unique h₂
  suffices hs : Function.Surjective (fderiv ℂ (auxiliaryMap k) p.2.1) from
    ⟨(LinearMap.injective_iff_surjective (f:=(fderiv ℂ (auxiliaryMap k) p.2.1).toLinearMap)).mpr hs,hs⟩
  intro y
  obtain ⟨v,hv⟩ := hb.2 (Function.extend o y 0)
  refine ⟨T v,?_⟩
  change ((fderiv ℂ (auxiliaryMap k) (T p)).comp T) v = y
  rw [←he',ContinuousLinearMap.comp_apply,hv]
  funext i
  exact (Limit.order_injective hn (Nat.zero_le k)).extend_apply y 0 i

end XXZ.Paper93B.Centre
