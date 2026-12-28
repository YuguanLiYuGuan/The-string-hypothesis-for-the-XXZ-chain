import StringsIX.RatDifferentPhase
import StringsIX.RatDifferentEndpoint
import StringsIX.RatDifferentDerivative

/-! Input from the impurity lemma. Holomorphy is required only off
the zeros of g_d, and nontriviality at one such point for each d > 0.
At the translated argument, the two factors become the endpoints
with indices i and j. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 700000
variable {a c b : ℂ} {f g E : ℂ → ℂ}
open Impurity
variable {W : Q.Weights} {t : ℝ} {i j : ℤ} {z : ℂ}

def Good (W : Q.Weights) (d : ℕ) (y : ℂ) :=
  phi W (-y+d*W.η) ≠ 0 ∧ phi W (-y-d*W.η) ≠ 0

theorem good_pair (hij : i ≤ j) (hi : clean W i z) (hj : clean W j z) :
    Good W (j-i).toNat (z+((i+j:ℤ):ℂ)*W.η) := by
  have hn : ((j-i).toNat:ℂ) = (j:ℂ)-i := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega),Int.cast_sub]
  rw [Good, hn]
  push_cast
  rw [show -(z+((i:ℂ)+j)*W.η)+(j-i:ℂ)*W.η = -z-2*i*W.η by ring,
    show -(z+((i:ℂ)+j)*W.η)-(j-i:ℂ)*W.η = -z-2*j*W.η by ring]
  exact ⟨hi,hj⟩

theorem clean_zero (hw : Separated W 0) (hi : i ≠ 0) : clean W i 0 := by
  have h := hw (-2*i) (by omega)
  push_cast at h
  rw [show (-2:ℂ)*i*W.η + I*0 = -(0:ℂ)-2*i*W.η by ring] at h
  exact h

theorem clean_eventually (hw : W.s W.η ≠ 0) (i : ℤ) :
    ∀ᶠ z in 𝓝[≠] (0:ℂ), clean W i z :=
  ((endpoint_away hw (-(2*i*W.η))).filter_mono (nhdsNE_le_codiscrete 0)).mono
    fun z hz => by rwa [clean,sub_eq_add_neg]

structure Source (W : Q.Weights) (t : ℝ) where
  Z : ℝ → ℕ → ℂ → ℂ
  Zb : ℕ → ℂ → ℂ
  analytic : ∀ d y, Good W d y → AnalyticAt ℂ (Z t d) y ∧ AnalyticAt ℂ (Zb d) y
  nontrivial : ∀ d, 0 < d → ∃ y, Good W d y ∧ Z t d y ≠ 0
  deriv : ∀ d y, Good W d y → HasDerivAt (fun u => Z u d y) (Zb d y) t

namespace Source
variable (P : Source W t)

theorem away (hw : W.s W.η ≠ 0) (d : ℕ) : Away (P.Z t d) := by
  filter_upwards [endpoint_away hw (d*W.η),endpoint_away hw (-(d*W.η))] with z hp hn
  exact (P.analytic d z ⟨hp,by rwa [sub_eq_add_neg]⟩).1

theorem pair_zero (hw : Separated W 0) (hij : i ≤ j) (hi : i ≠ 0) (hj : j ≠ 0) :
    AnalyticAt ℂ (minor (P.Z t) W.η i j) 0 ∧ AnalyticAt ℂ (minor P.Zb W.η i j) 0 := by
  have ha := P.analytic _ _ (good_pair hij (clean_zero hw hi) (clean_zero hw hj))
  let c := ((i+j:ℤ):ℂ)*W.η
  have hf : AnalyticAt ℂ (fun z => z+c) 0 := analyticAt_id.add analyticAt_const
  exact ⟨ha.1.comp (f:=fun z => z+c) (x:=0) hf,ha.2.comp (f:=fun z => z+c) (x:=0) hf⟩

theorem pair_nonzero (hw : W.s W.η ≠ 0) (hij : i < j) :
    ¬ ∀ᶠ z in 𝓝[≠] (0:ℂ), minor (P.Z t) W.η i j z = 0 := by
  let c := ((i+j:ℤ):ℂ)*W.η
  let A := minor (P.Z t) W.η i j
  let U := {z | AnalyticAt ℂ A z}
  have hu : U ∈ codiscrete ℂ := (P.away hw (j-i).toNat).translate c
  obtain ⟨y,hy,hn⟩ := P.nontrivial (j-i).toNat (by omega)
  have ha : AnalyticAt ℂ (P.Z t (j-i).toNat) (y-c+c) := by
    rw [sub_add_cancel];exact (P.analytic _ _ hy).1
  have hm : y-c ∈ U :=
    ha.comp (f:=fun z => z+c) (x:=y-c) (analyticAt_id.add analyticAt_const)
  intro he
  have hz := from_puncture (nhdsNE_le_codiscrete 0 hu) (connected hu)
    (show AnalyticOnNhd ℂ A U from fun _ h' => h') he _ hm
  change P.Z t (j-i).toNat (y-c+c) = 0 at hz
  exact hn (by rwa [sub_add_cancel] at hz)

def impurity (hw : Separated W 0) : Impurity W.η where
  Z := P.Z t
  Zb := P.Zb
  analytic := fun _ _ h hi hj => (P.pair_zero hw h hi hj).1
  analytic_b := fun _ _ h hi hj => (P.pair_zero hw h hi hj).2
  nontrivial := fun _ _ h _ _ => P.pair_nonzero hw.nonzero h

theorem endpoints (hw : Separated W 0) : (P.impurity hw).Endpoints :=
  fun d y hp hm => P.analytic d y ⟨hp,hm⟩

end Source

#print axioms XXZ.AnnalsGibbs.Distinct.good_pair
#print axioms XXZ.AnnalsGibbs.Distinct.clean_zero
#print axioms XXZ.AnnalsGibbs.Distinct.Source.pair_zero
#print axioms XXZ.AnnalsGibbs.Distinct.Source.pair_nonzero
#print axioms XXZ.AnnalsGibbs.Distinct.Source.impurity
#print axioms XXZ.AnnalsGibbs.Distinct.Source.endpoints
end XXZ.AnnalsGibbs.Distinct
end
