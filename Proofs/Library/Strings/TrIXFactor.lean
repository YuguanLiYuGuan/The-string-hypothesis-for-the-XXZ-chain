import StringsIX.TrIXTrace
import StringsIX.ImpxIXBoundary
import StringsIX.BandIXDisk

noncomputable section
namespace XXZ.StringsIX.TraceLimit
open Complex Filter Metric
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 900000
variable {n k m : ℕ} {x y d C B r q p : ℝ} {t : ℂ} {f : ℂ → ℂ}
variable {Z A : ℕ → ℂ → ℂ}
open XXZ.AnnalsGibbs XXZ.AnnalsGibbs.Gibbs Gibbs.Bond Gibbs.Bond.Energy
open Product Centered Centered.Cluster Finset Matrix 
open XXZ.StringsIX.Resonance.Model XXZ.Step61.Site.Fusion.Spin.Pass
open XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
open scoped Matrix.Norms.L2Operator
variable {b z Δ ε γ : ℝ} {P Q : ChainOp} {ι : Bool}
open SeriesEnd

theorem factor (h : BergamaschiChen (linkTemperature b z Δ))
    (hp : Side false P) (hq : Side true Q) {a b' : ℂ}
    (ha : Tendsto (fun n => mean (freeExponent b z Δ n) (P n)) atTop (𝓝 a))
    (hb : Tendsto (fun n => mean (freeExponent b z Δ n) (Q n)) atTop (𝓝 b')) :
    Tendsto (fun n => mean (freeExponent b z Δ n) (P n * Q n)) atTop (𝓝 (a*b')) := by
  obtain ⟨C,g,_,_,_,hC,hg,_,_,_,hc,_⟩ := h
  have hcorr := hc _ (nearby_links b z Δ).self_of_nhds
  unfold Side at hp
  obtain ⟨k,hk,hp,hq⟩ := ((eventually_gt_atTop 0).and (hp.and (right_eq hq))).exists
  let H := freeExponent b z Δ
  have hd : Tendsto (fun n => mean (H n) (P n*Q n)-mean (H n) (P n)*mean (H n) (Q n))
      atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => n-k-k+1) atTop atTop := by
      refine tendsto_atTop.2 (fun a => ?_)
      filter_upwards [eventually_ge_atTop (a+2*k)] with n hn
      omega
    refine squeeze_zero_norm' ?_ ((exp_decay (C*‖P k‖*‖Q k‖) hg).comp ht)
    filter_upwards [eventually_ge_atTop (2*k)] with n hn
    have h1 : OnPrefix k (P n)ᴴ ∧ ‖(P n)ᴴ‖ ≤ ‖P k‖ := by
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ n by omega)
      rw [hp]
      change OnPrefix k (Product.join false _ (1:Product.Physical m))ᴴ ∧ _
      rw [join_adjoint,conjTranspose_one]
      refine ⟨⟨m,rfl,(P k)ᴴ,rfl⟩,?_⟩
      rw [Matrix.l2_opNorm_conjTranspose]
      exact (norm_join false (P k) (1:Product.Physical m)).trans_eq (by rw [norm_one,mul_one])
    have h2 : OnSuffix (n-k) (Q n) ∧ ‖Q n‖ ≤ ‖Q k‖ := by
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show k ≤ n by omega)
      rw [hq,Nat.add_sub_cancel]
      exact ⟨⟨k,rfl,Q k,rfl⟩,(norm_join false (1:Product.Physical m) (Q k)).trans_eq
        (by rw [norm_one,one_mul])⟩
    have hc' := hcorr n k (n-k) hk (by omega) (by omega) _ _ h1.1 h2.1
    rw [Gibbs.connected,conjTranspose_conjTranspose] at hc'
    refine hc'.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1.2 hC.le) h2.2
      (norm_nonneg _) (by positivity)

  simpa only [H,sub_add_cancel,zero_add] using hd.add (ha.mul hb)

theorem factor_disk (h : ∀ t, BergamaschiChen (linkTemperature t z Δ))
    (hp : Side false P) (hq : Side true Q)
    (ha : Disk b r (fun t n => mean (freeExponent t z Δ n) (P n)) (C^k))
    (hb : Disk b r (fun t n => mean (freeExponent t z Δ n) (Q n)) (C^k)) :
    Disk b r (fun t n => mean (freeExponent t z Δ n) (P n * Q n)) ((C*C)^k) := by
  obtain ⟨a,h1,h2,h3⟩ := ha
  obtain ⟨f,h4,h5,h6⟩ := hb
  refine ⟨fun u => a u*f u,h1.mul h4,fun u hu => ?_,fun t ht =>
    factor (h t) hp hq (h3 t ht) (h6 t ht)⟩
  rw [norm_mul,mul_pow]
  exact mul_le_mul (h2 u hu) (h5 u hu) (norm_nonneg _) ((norm_nonneg _).trans (h2 u hu))

#print axioms factor
#print axioms factor_disk
end XXZ.StringsIX.TraceLimit
end
