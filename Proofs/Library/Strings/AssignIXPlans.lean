import StringsIX.AssignIXDesign
import StringsIX.AssignIXLoss

/-! Deterministic truncation data independent of the eigenline. -/
noncomputable section
namespace XXZ.StringsIX.Assign
open XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open MeasureTheory Filter Set LineMeasures.Cylinder
open scoped Classical Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 790000
local instance : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩
local notation "Sph" => OnePoint ℂ

variable {J : Type} {l : J → ℕ} {m : J → Measure Base}
    [∀ j, IsFiniteMeasure (m j)] {D : Set ℝ} {η ν factor : ℝ}
open XXZ.Annals.Matching XXZ.Annals.Matching.Layout LineMeasures
open XXZ.StringsIX.Resonance.Opp.Absolute
variable {u : J → Angle} {a : Angle} {F : Finset (J × ℤ)}


structure Plans (u : J → Angle) (a : Angle) (l : J → ℕ)
    (m : J → Measure Base) (D : Set ℝ) (factor ν : ℝ) where
  lengths : ∀ j, 0 < l j
  region : IsOpen D
  pos : 0 < factor
  finite : ℕ → Finset (J × ℤ)
  radius : ℕ → ℝ
  mesh : ℕ → ℝ
  hmesh : Tendsto mesh atTop (𝓝 0)
  rad : ∀ n, 0 < radius n
  small : ∀ n, radius n < mesh n
  upper : ∀ n, mesh n ≤ 1
  total : ∀ n, ν - mesh n < ∑ g ∈ finite n, amount l m D (mesh n) factor g
  limit : ∀ n, (∑ g ∈ finite n, amount l m D (mesh n) factor g) ≤ ν
  boxes : ∀ n, Boxes (binbox (u:=u) (a:=a) (l:=l) (F:=finite n) D (mesh n) (radius n))

theorem plans [∀ j, NullSingletonClass (m j)]
    (u : J → Angle) (a : Angle) (hl : ∀ j, 0 < l j) (hd : IsOpen D)
    (hf : 0 < factor)
    (hν : HasSum (fun j => (l j:ℝ) * (factor * (m j).real (Subtype.val ⁻¹' D))) ν) :
    Nonempty (Plans u a l m D factor ν) := by
  let ε := fun n : ℕ => 1 / ((n:ℝ)+1)
  have he (n) : 0 < ε n := by unfold ε; positivity
  choose f hf₁ hf₂ using fun n => exhaust hf hd (he n) hν
  choose r hr hr' hb using fun n => narrow hd (he n) u a l (f n)
  exact ⟨⟨hl,hd,hf,f,r,ε,tendsto_one_div_add_atTop_nhds_zero_nat,hr,hr',
    fun n => (div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr
      (by linarith [Nat.cast_nonneg (α:=ℝ) n]),hf₁,hf₂,hb⟩⟩

namespace Plans
variable (p : Plans u a l m D factor ν)

def layout (n : ℕ) :=
  design u a m D (p.mesh n) p.lengths p.pos (p.finite n)

def rect (n : ℕ) :=
  binbox (u:=u) (a:=a) (l:=l) (F:=p.finite n) D (p.mesh n) (p.radius n)

theorem close (n : ℕ) : ν - p.mesh n < (p.layout n).covered ∧ (p.layout n).covered ≤ ν := by
  rw [layout,design_mass]
  exact ⟨p.total n,p.limit n⟩

theorem covered : Tendsto (fun n => (p.layout n).covered) atTop (𝓝 ν) := by
  have h := (tendsto_const_nhds (x:=ν)).sub p.hmesh
  rw [sub_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds
    (fun n => (p.close n).1.le) (fun n => (p.close n).2)

#print axioms close
#print axioms covered
end Plans
#print axioms plans
end XXZ.StringsIX.Assign
end
