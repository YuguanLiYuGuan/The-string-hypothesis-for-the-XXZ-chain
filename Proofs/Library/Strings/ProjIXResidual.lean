import StringsIX.ProjIXColumn

/-! The normalized residual at zero maps every column into the
singlet subspace with zero component at the top height. All later
powers there decay by the strict one-site estimate. -/
noncomputable section
namespace XXZ.StringsIX.Highest
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open Step61.Site.Fusion Bethe
open Step61.Site.Fusion.Spin hiding localAction
open Complex Filter Finset Singlet Resonance.Model QtmClose
open scoped Topology
set_option maxHeartbeats 750000
variable {n : ℕ} (c : Resonance.Model)


open Matrix Reduction
open scoped Matrix.Norms.Operator
variable {c} {z : ℝ}

def Branch.residual (v : Branch c z n) := rest (distinguished c n) (v.line 0) (v.scaled 0)

theorem Branch.res_apply (v : Branch c z n) (w : Vec c n) (i : Fin c.s)
    (x : Singlet.State n) :
    (v.residual *ᵥ w) (i,x) = if i = c.topHeight then 0 else
      (v.value 0)⁻¹ * joint c z 0 w (i,x) := by
  rw [residual,v.initial,rest,sub_mulVec,vecMulVec_mulVec]
  change (v.scaled 0 *ᵥ w) (i,x) - ref c n (i,x) * (v.scaled 0 *ᵥ w) (distinguished c n) = _
  rw [v.scale_vec]
  by_cases he : i = c.topHeight
  · subst i
    simp only [ref,distinguished,↓reduceIte,Pi.smul_apply,smul_eq_mul]
    rw [range_subspace c z w c.topHeight x,mul_left_comm,sub_self]
  simp [ref,he]

theorem Branch.res_support (v : Branch c z n) (w : Vec c n) :
    supported c (v.residual *ᵥ w) := by
  intro i x
  rw [v.res_apply,v.res_apply,range_subspace c z w i x]
  split <;> ring

def rate (c : Resonance.Model) (z : ℝ) (i : Fin c.s) :=
  if i = c.topHeight then (0:ℂ) else c.extraEntry z i / c.extraEntry z c.topHeight

theorem rate_strict (hp : c.p.Coprime c.s) (hw : c.w.im = Real.pi) (z : ℝ) (i : Fin c.s) :
    ‖rate c z i‖ < 1 := by
  unfold rate
  split
  · simp
  · rw [norm_div,div_lt_one (norm_pos_iff.mpr (lambda_ne c z))]
    exact c.extra_strict hp hw z i (by assumption)

theorem Branch.powers (v : Branch c z n) (w : Vec c n) (i : Fin c.s)
    (x : Singlet.State n) (k : ℕ) :
    (v.residual^(k+1) *ᵥ w) (i,x) = (rate c z i)^k * (v.residual *ᵥ w) (i,x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hs : supported c (v.residual^(k+1) *ᵥ w) := by
      rw [pow_succ',← mulVec_mulVec]; exact v.res_support _
    rw [pow_succ' v.residual (k+1),← mulVec_mulVec,v.res_apply,act c z hs,ih,v.base]
    unfold rate
    split <;> simp only [pow_succ] <;> ring

theorem Branch.decay (v : Branch c z n) (hp : c.p.Coprime c.s) (hw : c.w.im = Real.pi) :
    Tendsto (fun k : ℕ => v.residual ^ k) atTop (𝓝 0) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  apply tendsto_pi_nhds.mpr
  rintro ⟨i,x⟩
  apply tendsto_pi_nhds.mpr
  intro j
  have h := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    (rate_strict hp hw z i)).mul_const ((v.residual *ᵥ Pi.single j 1) (i,x))
  rw [zero_mul] at h
  exact h.congr fun k => by
    rw [← v.powers, Matrix.mulVec_single_one]
    rfl

#print axioms Branch.res_apply
#print axioms Branch.res_support
#print axioms rate_strict
#print axioms Branch.powers
#print axioms Branch.decay
end XXZ.StringsIX.Highest
end
