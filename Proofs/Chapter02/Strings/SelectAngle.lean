import StringsIX.SelectFixed

/-! Along the curve in t the boundary parameters stay fixed. On every
joint eigenline choose a real projective Baxter solution, with one
coefficient fixed to one throughout a neighbourhood. The intersection
of these neighbourhoods is taken at fixed L. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open Matrix Complex Filter WithLp
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open scoped Topology ComplexConjugate
set_option maxHeartbeats 1350000

/-- Orthonormal joint eigenvectors and joint eigenvalues analytic in
the angle. At this stage no TQ polynomial has been selected. -/
def Branches (per : Bool) (L M : ℕ) (t b d : ℝ)
    (B : ℝ → Frame L M) (τ : ℝ → Values L M) : Prop :=
  ∀ᶠ r in 𝓝 t, ∀ i,
    (∀ u, transfer per L M r b d u *ᵥ (B r i).ofLp = τ r i u • (B r i).ofLp) ∧
    (∀ u, AnalyticAt ℝ (fun x => τ x i u) r) ∧
    ∀ j, AnalyticAt ℝ (fun x => B x i j) r

def AtAngle (per : Bool) (L M : ℕ) (t b d : ℝ)
    (V : Frame L M) (f : Values L M) (c : Coeff L M) : Prop :=
  ∃ (B : ℝ → Frame L M) (τ : ℝ → Values L M) (q : ℝ → Coeff L M)
      (j : Sector L M → Fin (M+1)),
    B t = V ∧ τ t = f ∧ q t = c ∧ Branches per L M t b d B τ ∧
    ∀ᶠ r in 𝓝 t, Fixed per L M r b d (B r) (τ r) (q r) ∧
      ∀ i, AnalyticAt ℝ (fun x => q x i) r ∧ q r i (j i) = 1

variable {per : Bool} {L M : ℕ} {t b d : ℝ} {B : ℝ → Frame L M} {τ : ℝ → Values L M}

theorem Branches.choose_one (h : Branches per L M t b d B τ) (hn : sinh (I*t) ≠ 0)
    (i : Sector L M) :
    ∃ (j : Fin (M+1)) (c : ℝ → Fin (M+1) → ℂ), ∀ᶠ r in 𝓝 t,
      AnalyticAt ℝ c r ∧ c r j = 1 ∧ (equation per L M r b d (τ r i)).RealSolution (c r) := by
  have hv : ∀ᶠ r in 𝓝 t, ∃ w : Sector L M → ℂ, w ≠ 0 ∧
      ∀ u, transfer per L M r b d u *ᵥ w = τ r i u • w := by
    filter_upwards [h] with r hr
    exact ⟨(B r i).ofLp,(ofLp_eq_zero 2).ne.mpr ((B r).orthonormal.ne_zero i),(hr i).1⟩
  have he : ∀ᶠ r in 𝓝 t, ∀ u, AnalyticAt ℝ (fun x => τ x i u) r :=
    h.mono fun r hr => (hr i).2.1
  cases per
  · exact Open.branch_open (a:=id) (g:=fun _ => b) (h:=fun _ => d) (τ:=fun x => τ x i)
      (List.nodup_finRange L) (fun j => List.mem_finRange j)
      analyticAt_id analyticAt_const analyticAt_const hn hv he
  · exact branch_periodic (t:=id) (φ:=fun _ => b) (τ:=fun x => τ x i) (l:=chain L)
      (List.nodup_reverse.mpr (List.nodup_finRange L)) (by simp [chain])
      analyticAt_id analyticAt_const hv he

theorem Branches.select (h : Branches per L M t b d B τ) (hn : sinh (I*t) ≠ 0) :
    ∃ c, AtAngle per L M t b d (B t) (τ t) c := by
  choose j c hc using h.choose_one hn
  let q : ℝ → Coeff L M := fun r i => c i r
  refine ⟨q t,B,τ,q,j,rfl,rfl,rfl,h,?_⟩
  filter_upwards [h,eventually_all.mpr hc] with r hr hh
  exact ⟨fun i => ⟨(hr i).1,(hh i).2.2⟩,fun i => ⟨(hh i).1,(hh i).2.1⟩⟩

theorem AtAngle.fixed {V : Frame L M} {f : Values L M} {c : Coeff L M}
    (h : AtAngle per L M t b d V f c) : Fixed per L M t b d V f c := by
  obtain ⟨B,τ,q,j,rfl,rfl,rfl,_,ha⟩ := h
  exact ha.self_of_nhds.1

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Branches.choose_one
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Branches.select
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.AtAngle.fixed
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
end
