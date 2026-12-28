import XXZ.PhaseFourStationJet

/-! A sufficient input from the analytic change of coordinates in
step 65, station §2. The disk radius may depend on the anisotropy
but is common to the 2n directions. Every row of the differential
is evaluated in the same physical frame. -/
noncomputable section
open Filter Set Metric Matrix
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step65.Station
open Step37
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {R K : ℝ} {d : ℕ} {ζ : ℂ}
open Step33 Step61.Site Step37.FcWronskian Det Step60.Free
variable {n : ℕ} {x : ℝ} {α : ℂ} {O : Step34.Mat n} {H : ℂ → FcMat n}
    {P : Formula n} {w : Word n → Index n → ℂ}

def tested (M : FcMat n) (K : ℝ) :=
  ∀ v : Word n → ℝ, v ⬝ᵥ v = 1 →
    ‖(fun i => (v i : ℂ)) ⬝ᵥ (M *ᵥ (fun i => (v i : ℂ)))‖ ≤ K

structure Disk (P : Formula n) (α : ℂ) (R K : ℝ) : Prop where
  read : UnscaledRead P
  valid : Eligible P α 0
  radius : 0 < R
  bound : ∀ j, tested (recovered P (α,0) j) K
  curves : ∀ k : Index n, ∃ (ζ : ℂ) (A : ℂ → Index n → FcMat n),
    IsPrimitiveRoot ζ (fcDirectionDegree k) ∧
    A 0 = recovered P (α,0) ∧
    (∀ j, AnalyticOnNhd ℂ (fun t => A t j) (ball 0 R)) ∧
    (∀ᶠ t : ℂ in 𝓝 0, ∀ j, A (ζ*t) j = A t j) ∧
    (∀ᶠ t : ℂ in 𝓝 0, ∀ j, (Universal.fixed n (Complex.cosh α) j).matrix (A t) =
      (Pi.single k (-(t ^ fcDirectionDegree k)) : Index n → ℂ) j • (1:FcMat n)) ∧
    (∀ j t, t ∈ ball (0:ℂ) R → tested (A t j) K)

theorem test_frame (h : PhysicalFrame x O H) (hx : (x:ℂ) = 2*Complex.cosh α)
    {M : FcMat n} (hm : tested M K) (i : Word n) :
    ‖Step61.Site.column H i α ⬝ᵥ (M *ᵥ Step61.Site.column H i α)‖ ≤ K := by
  have ho : (fun j => O j i) ⬝ᵥ (fun j => O j i) = 1 := by
    change (Oᵀ * O) i i = _
    rw [h.ortho,Matrix.one_apply_eq]
  have e : Step61.Site.column H i α = fun j => (O j i : ℂ) := by
    funext j
    rw [Step61.Site.column,Step61.Site.along,←hx,h.at_center]
    rfl
  rw [e]
  exact hm _ ho

namespace Disk
variable (hd : Disk P α R K) (h : PhysicalFrame x O H) (hx : (x:ℂ) = 2*Complex.cosh α)
    (hw : ∀ i j, EvalAt α (Step61.Site.column H i α) (fun p => p.w j) (w i j))
include hd h hx hw

theorem coordinate (i : Word n) (j : Index n) : ‖w i j‖ ≤ K := by
  have ht := test_frame h hx (hd.bound j) i
  rw [action hd.read hd.valid (hw i) j,dotProduct_smul,smul_eq_mul,show
    Step61.Site.column H i α ⬝ᵥ Step61.Site.column H i α = 1 from ortho (physical h hx) i,mul_one] at ht
  exact ht

theorem inverse (hr : R ≤ 1) (hK : 0 ≤ K) (i : Word n) :
    ∃ D : Isotropic.Square n, J (Complex.cosh α) (w i) * D = 1 ∧
      ∀ j k, ‖D j k‖ ≤ 2*K/R^(4*n) := by
  apply right
  intro k
  obtain ⟨ζ,A,hζ,h0,ha,hc,he,hb⟩ := hd.curves k
  have ho := physical h hx
  have hu (j) (i) : A 0 j *ᵥ Step61.Site.column H i α = w i j • Step61.Site.column H i α := by
    rw [h0]
    exact action hd.read hd.valid (hw i) j
  rw [Universal.fixed_eval]
  obtain ⟨b,hb₁,hb₂⟩ := Station.diagonal _ A k (fcDirectionDegree_pos k) hζ hd.radius ha hc he
    (w i) (Step61.Site.column H i α) (Step61.Site.column H i α) (ortho ho i)
      (fun j => rows (w:=fun a => w a j) ho (hu j) i)
      (fun j => hu j i) (fun j t ht => test_frame h hx (hb j t ht) i)
  refine ⟨b,hb₁,fun j => (hb₂ j).trans ?_⟩
  exact div_le_div_of_nonneg_left (by positivity) (pow_pos hd.radius _)
    (pow_le_pow_of_le_one hd.radius.le hr (by unfold fcDirectionDegree; omega))

end Disk
end XXZ.Step65.Station
end
