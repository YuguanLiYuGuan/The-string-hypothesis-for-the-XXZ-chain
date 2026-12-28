import XXZ.PhaseFourStationGap
import XXZ.PhaseFourHardyColumn
import XXZ.PhaseFourRegularLines
import XXZ.PhaseFourDetOrbitData

/-! Transfer the same disk bounds to the real branches used both in the
discriminant disk argument and in the branchwise average. -/
noncomputable section
open Filter Set Real
open scoped Topology
namespace XXZ.Step65.Station
open Step33 Step37 Step37.FcWronskian Det Arithmetic Arithmetic.Near Step70 Step70.Shift Orbits
variable {n m : ℕ} {x δ b : ℝ}

def Uniform (n m : ℕ) (b : ℝ) : Prop :=
  ∀ x ∈ Ioo (-2:ℝ) 2, ∀ δ ∈ Ioc (0:ℝ) 1, Avoids n δ x →
    ∃ R K, Frames n (param x) R K ∧ R ≤ 1 ∧ exp (-(b*cost x)) ≤ R ∧
      0 ≤ K ∧ K ≤ control n m x b δ

theorem control_le (hx : x ∈ Ioo (-2:ℝ) 2) (hb : 0 ≤ b) (hd : 0 < δ) :
    control n m x b δ ≤ control n m x (5*b+1) δ := by
  have h : 0 ≤ cost x := zero_le_one.trans (one_cost hx)
  unfold control
  gcongr
  linarith

theorem regular (hn : 0 < n) (hb : 0 ≤ b) (hu : Uniform n m b) :
    RegularBounds n (5*b+1) m := by
  intro x hx δ hd ha
  obtain ⟨R,K,hh,hr,hR,hk,hK⟩ := hu x hx δ hd ha
  obtain ⟨O,H,w,hw,hf,he,-⟩ := Physical.regular_lines (resume hx hd.1 ha) (param_eq hx)
  have hc := hh.coordinate hw.physical (param_eq hx) (w:=fun i => w i (param x)) he
  have hi := hh.inverse hw.physical (param_eq hx) (w:=fun i => w i (param x)) he hr hk
  refine ⟨_,_,param_eq hx,fun i => continuousAt_pi.mpr fun j => (hf i j).continuousAt,
    hw.homogeneous,hw.product,fun i j => (hc i j).trans (hK.trans (control_le hx hb hd.1)),?_⟩
  intro i
  obtain ⟨D,hD,hb'⟩ := hi i
  exact ⟨D,hD,fun j k => (hb' j k).trans (enlarge hn hx hd.1 hR hK)⟩

end XXZ.Step65.Station
end
