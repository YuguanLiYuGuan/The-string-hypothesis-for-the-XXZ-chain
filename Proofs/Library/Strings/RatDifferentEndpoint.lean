import StringsIX.RatDifferentDomain

/-! Analyticity away from the two endpoint factors gives continuation
of all required minors outside closed discrete sets. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 700000
variable {a c b : ℂ} {f g E : ℂ → ℂ}
variable {W : Q.Weights}

theorem endpoint_away (hw : W.s W.η ≠ 0) (c : ℂ) :
    ∀ᶠ z in codiscrete ℂ, phi W (-z+c) ≠ 0 := by
  have ha : AnalyticOnNhd ℂ (fun z => phi W (-z+c)) Set.univ := by
    intro z _
    exact (phi_analytic W _).comp (f:=fun w => -w+c) (x:=z)
      (analyticAt_id.neg.add analyticAt_const)
  rcases ha.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with he | he
  · have h := he (Set.mem_univ (c-2*W.η))
    change phi W (-(c-2*W.η)+c) = 0 at h
    rw [phi,show (-(c-2*W.η)+c)/2 = W.η by ring] at h
    exact False.elim (hw h)
  exact he

namespace Impurity
variable {I : Impurity W.η}

/-- The analytic input from the impurity lemma. The index 0 is the
identically zero function. -/
def Endpoints (I : Impurity W.η) :=
  ∀ (d : ℕ) (z : ℂ), phi W (-z+d*W.η) ≠ 0 → phi W (-z-d*W.η) ≠ 0 →
    AnalyticAt ℂ (I.Z d) z ∧ AnalyticAt ℂ (I.Zb d) z

theorem Endpoints.global (h : I.Endpoints) (hw : W.s W.η ≠ 0) : I.Global := by
  have ha (d : ℕ) : ∀ᶠ z in codiscrete ℂ,
      AnalyticAt ℂ (I.Z d) z ∧ AnalyticAt ℂ (I.Zb d) z := by
    filter_upwards [endpoint_away hw (d*W.η),endpoint_away hw (-(d*W.η))] with z hp hn
    exact h d z hp (by rwa [sub_eq_add_neg])
  exact ⟨fun d => (ha d).mono fun _ hz => hz.1,fun d => (ha d).mono fun _ hz => hz.2⟩

def clean (W : Q.Weights) (k : ℤ) (z : ℂ) :=
  phi W (-z-2*k*W.η) ≠ 0

theorem Endpoints.pair (h : I.Endpoints) {i j : ℤ} (hij : i ≤ j) {z : ℂ}
    (hi : clean W i z) (hj : clean W j z) :
    AnalyticAt ℂ (I.F i j) z ∧ AnalyticAt ℂ (I.Fb i j) z := by
  have hn : ((j-i).toNat:ℂ) = (j:ℂ)-i := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega),Int.cast_sub]
  let c := ((i+j:ℤ):ℂ)*W.η
  have he := h (j-i).toNat (z+c) (by
    rw [hn,show -(z+c)+((j:ℂ)-i)*W.η = -z-2*i*W.η by unfold c;push_cast;ring]
    exact hi) (by
    rw [hn,show -(z+c)-((j:ℂ)-i)*W.η = -z-2*j*W.η by unfold c;push_cast;ring]
    exact hj)
  have ha : AnalyticAt ℂ (fun w => w+c) z := analyticAt_id.add analyticAt_const
  exact ⟨he.1.comp (f:=fun w => w+c) (x:=z) ha,he.2.comp (f:=fun w => w+c) (x:=z) ha⟩

/-- Nontriviality of any translated minor with nonnegative distinct
indices follows from that of the pair with both indices raised by one. -/
theorem Global.nontrivial_shift {η : ℂ} {J : Impurity η} (h : J.Global)
    {i j : ℕ} (hij : i < j) (c : ℂ) :
    ¬ ∀ᶠ z in 𝓝[≠] (0:ℂ), J.F i j (z+c) = 0 := by
  intro he
  let A := fun z => J.F i j (z+c)
  let U := {z | AnalyticAt ℂ A z}
  have hu : U ∈ codiscrete ℂ := (h.pair i j).translate c
  have hz := from_puncture (nhdsNE_le_codiscrete 0 hu) (connected hu)
    (show AnalyticOnNhd ℂ A U from fun _ h' => h') he
  apply J.nontrivial ((i:ℤ)+1) ((j:ℤ)+1) (by omega) (by omega) (by omega)
  have ht : ∀ᶠ z in 𝓝[≠] (0:ℂ), z+(2*η-c) ∈ U :=
    (shift_ne 0 (2*η-c)).eventually (nhdsNE_le_codiscrete _ hu)
  filter_upwards [ht] with z h'
  have e := hz _ h'
  change J.F i j (z+(2*η-c)+c) = 0 at e
  rw [show z+(2*η-c)+c = z+2*η by ring] at e
  rw [show z = (z+2*η) + -(2*η) by ring,minor_shift,add_sub_cancel_right,add_sub_cancel_right]
  exact e

end Impurity

#print axioms XXZ.AnnalsGibbs.Distinct.endpoint_away
#print axioms XXZ.AnnalsGibbs.Distinct.Impurity.Endpoints.global
#print axioms XXZ.AnnalsGibbs.Distinct.Impurity.Endpoints.pair
#print axioms XXZ.AnnalsGibbs.Distinct.Impurity.Global.nontrivial_shift
end XXZ.AnnalsGibbs.Distinct
end
