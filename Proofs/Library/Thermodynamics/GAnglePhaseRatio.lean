import XXZ.PhaseFourGAngleAssignmentDerivative
import XXZ.PhaseFourGAngleAssignmentIsolation
import XXZ.PhaseFourFusionSums

/-! Step 70, step70_assignment.md §2. Formula (3) uses the reflected
analytic factor W₋(z) = conj (W₊(conj z)). Compute the vertical
derivative of the logarithmic modulus and the derivative of the real
phase using any local analytic logarithm of this product. -/
noncomputable section
open Real Set Filter
open scoped Topology ComplexConjugate
namespace XXZ.Step70.Angles.Phase

def flip (f : ℂ → ℂ) : ℂ → ℂ := conj ∘ f ∘ conj
def rate (n x : ℝ) (f : ℂ → ℂ) := -(logDeriv f x).im/(2*n)
def branch (σ n : ℝ) (L : ℂ → ℂ) (x : ℝ) := σ*(L x).im/(2*π*n)

structure Regular (f : ℂ → ℂ) (x : ℝ) : Prop where
  ne : f x ≠ 0
  diff : DifferentiableAt ℂ f x

variable {x : ℝ} {f g : ℂ → ℂ}

theorem Regular.mul (hf : Regular f x) (hg : Regular g x) : Regular (f*g) x :=
  ⟨mul_ne_zero hf.ne hg.ne,hf.diff.mul hg.diff⟩

theorem Regular.div (hf : Regular f x) (hg : Regular g x) : Regular (f/g) x :=
  ⟨div_ne_zero hf.ne hg.ne,hf.diff.div hg.diff hg.ne⟩

theorem Regular.flip_deriv (hf : Regular f x) :
    HasDerivAt (flip f) (conj (deriv f x)) (x:ℂ) := by
  have hm := hf.diff.hasDerivAt.conj_conj
  rw [Complex.conj_ofReal] at hm
  exact hm

theorem Regular.reflected (hf : Regular f x) : Regular (flip f) x := by
  refine ⟨?_,hf.flip_deriv.differentiableAt⟩
  simp [flip,hf.ne]

theorem Regular.rate_mul (hf : Regular f x) (hg : Regular g x) (n : ℝ) :
    rate n x (f*g) = rate n x f + rate n x g := by
  simp only [rate,logDeriv_mul _ hf.ne hg.ne hf.diff hg.diff,Complex.add_im]
  ring

theorem Regular.rate_div (hf : Regular f x) (hg : Regular g x) (n : ℝ) :
    rate n x (f/g) = rate n x f - rate n x g := by
  simp only [rate,logDeriv_div _ hf.ne hg.ne hf.diff hg.diff,Complex.sub_im]
  ring

theorem Regular.rate_flip (hf : Regular f x) (n : ℝ) :
    rate n x (flip f) = -rate n x f := by
  have h : logDeriv (flip f) x = conj (logDeriv f x) := by
    rw [logDeriv_apply,hf.flip_deriv.deriv,logDeriv_apply,map_div₀]
    simp only [flip,Function.comp_apply,Complex.conj_ofReal]
  rw [rate,h,Complex.conj_im,rate]
  ring

structure Factors where
  U : ℂ → ℂ
  Z : ℂ → ℂ
  W : ℂ → ℂ
  T : ℂ → ℂ
  G : ℂ → ℂ

namespace Factors

/-- The extended segment has endpoints 0 and u+2v. The central pair
is v and u+v. The A and B used here are the finite fusion sums. -/
def ofData {α : ℝ} (t : Contour.Extension α) (D : ℂ → Fusion.Data) : Factors where
  U z := (D z).A t.v (t.u+t.v:ℕ)
  Z z := (D z).A 0 (t.u+2*t.v:ℕ)
  W z := (D z).B (t.u+t.v:ℕ) (t.u+2*t.v:ℕ)
  T z := (D z).h (t.u+t.v:ℕ)
  G z := (D z).h (t.u+2*t.v:ℕ)

def psi (a : Factors) := (a.U*a.Z*a.W)/(a.T*a.G*flip a.W)

structure Good (a : Factors) (x : ℝ) : Prop where
  U : Regular a.U x
  Z : Regular a.Z x
  W : Regular a.W x
  T : Regular a.T x
  G : Regular a.G x

variable {a : Factors}

theorem Good.psi_regular (h : a.Good x) : Regular a.psi x :=
  ((h.U.mul h.Z).mul h.W).div ((h.T.mul h.G).mul h.W.reflected)

theorem Good.rate_psi (h : a.Good x) (n : ℝ) :
    rate n x a.psi = rate n x a.U + rate n x a.Z + 2*rate n x a.W -
        rate n x a.T - rate n x a.G := by
  rw [psi,((h.U.mul h.Z).mul h.W).rate_div ((h.T.mul h.G).mul h.W.reflected),
    (h.U.mul h.Z).rate_mul h.W,h.U.rate_mul h.Z,
    (h.T.mul h.G).rate_mul h.W.reflected,h.T.rate_mul h.G,h.W.rate_flip]
  ring

end Factors

structure LocalLog (f L : ℂ → ℂ) (x : ℝ) : Prop where
  diff : DifferentiableAt ℂ L x
  exp : ∀ᶠ z in 𝓝 (x:ℂ), Complex.exp (L z) = f z

variable {L : ℂ → ℂ}

theorem LocalLog.derivative (h : LocalLog f L x) : deriv L x = logDeriv f x := by
  have he : HasDerivAt f (Complex.exp (L x) * deriv L x) (x:ℂ) :=
    h.diff.hasDerivAt.cexp.congr_of_eventuallyEq (h.exp.mono fun _ he => he.symm)
  rw [logDeriv_apply,he.deriv,← h.exp.self_of_nhds]
  field_simp [Complex.exp_ne_zero]

theorem LocalLog.branch_deriv (h : LocalLog f L x) (σ n : ℝ) :
    deriv (branch σ n L) x = -(σ/π)*rate n x f := by
  have hi : HasDerivAt (fun t : ℝ => (L t).im) (deriv L x).im x := by
    have he := (h.diff.hasDerivAt.mul_const (-Complex.I)).real_of_complex
    simpa [Complex.mul_re] using he
  unfold branch
  rw [((hi.const_mul σ).div_const _).deriv,h.derivative,rate]
  ring

theorem Regular.exists_localLog (h : Regular f x) : ∃ L, LocalLog f L x := by
  let F (z : ℂ) := f z / f x
  have hd : DifferentiableAt ℂ F x := h.diff.div_const _
  have hs : F x ∈ Complex.slitPlane := by simp [F,h.ne]
  refine ⟨fun z => Complex.log (F z) + Complex.log (f x),⟨(hd.clog hs).add_const _,?_⟩⟩
  filter_upwards [h.diff.continuousAt.eventually_ne h.ne] with z hz
  rw [Complex.exp_add,Complex.exp_log (show F z ≠ 0 from div_ne_zero hz h.ne),Complex.exp_log h.ne]
  exact div_mul_cancel₀ _ h.ne

def vertical (n x : ℝ) (f : ℂ → ℂ) :=
  deriv (fun y : ℝ => log ‖f ((x:ℂ)+y*Complex.I)‖) 0 / (2*n)

theorem Regular.vertical_eq (h : Regular f x) (n : ℝ) : vertical n x f = rate n x f := by
  obtain ⟨L,hl⟩ := h.exists_localLog
  let w (z : ℂ) := (x:ℂ)+z*Complex.I
  have hw : HasDerivAt w Complex.I (↑(0:ℝ)) := by
    simpa [w] using (((hasDerivAt_id' (0:ℂ)).mul_const Complex.I).const_add (x:ℂ))
  have hw0 : w (↑(0:ℝ)) = x := by simp [w]
  have hd : HasDerivAt L (logDeriv f x) (w (↑(0:ℝ))) := by
    rw [hw0,← hl.derivative]
    exact hl.diff.hasDerivAt
  have he := (hd.comp _ hw).real_of_complex
  have ht : Tendsto (fun y : ℝ => w y) (𝓝 0) (𝓝 (x:ℂ)) := by
    simpa [w] using (hw.comp_ofReal.continuousAt.tendsto)
  have hy : HasDerivAt (fun y : ℝ => log ‖f (w y)‖)
      ((logDeriv f x)*Complex.I).re 0 := by
    refine he.congr_of_eventuallyEq ?_
    filter_upwards [ht.eventually hl.exp] with y ha
    rw [← ha,Complex.norm_exp,log_exp]
    rfl
  unfold vertical rate
  change deriv (fun y : ℝ => log ‖f (w y)‖) 0 / _ = _
  rw [hy.deriv,Complex.mul_I_re]

end XXZ.Step70.Angles.Phase
end
