import AFOResponse
/-! The field derivative of the nonlinear equation, before pairing. -/
noncomputable section
open MeasureTheory Filter Set BoundedContinuousFunction
open scoped Classical Real Topology ContDiff

namespace XXZ.AnnalsGibbs.TBA.Plane.Direct

variable {α : ℝ} {J j : ℕ}


def DL (α b z : ℝ) (j : ℕ) := deriv (fun t => lE α b t j) z

def explicitField (α b z : ℝ) (j : ℕ) : ℝ →ᵇ ℝ :=
  ofNormedAddCommGroup (fun x => dz α z j (lE α b z j x)) (by
    unfold dz
    by_cases hd : (row α j).d = 0
    · simp_rw [fun x => (hasDerivAt_hP_z hd z (lE α b z j x)).deriv]
      unfold thp thm
      have hc := map_continuous (lE α b z j)
      fun_prop (disch := intros; positivity)
    · simp only [hP, ite_eq_right hd, deriv_const']
      exact continuous_const)
    ((((row α j).u + (row α j).v : ℕ) : ℝ) / 2)
    (fun _ => (Real.norm_eq_abs _).le.trans (dz_bound _ _ _ _))

def DH (α b z : ℝ) (j : ℕ) : ℝ →ᵇ ℝ :=
  qE α b z j * DL α b z j + explicitField α b z j

theorem DH_apply (b z x : ℝ) (hj : 1 ≤ j) :
    DH α b z j x =
      qP α z j (lE α b z j x) * DL α b z j x + dz α z j (lE α b z j x) := by
  change qE _ _ _ _ x * _ + _ = _
  rw [qE_apply _ _ _ hj]
  rfl

theorem DL_spec (h : Complete α J) (hj : 1 ≤ j) (hj' : j ≤ J) (b z x : ℝ) :
    HasDerivAt (fun y => lE α b y j x) (DL α b z j x) z :=
  by
  have he := (evalCLM ℝ x).hasFDerivAt.comp_hasDerivAt z
    (((rowC1 h hj hj' (B := fun _ => b) (Z := id) contDiff_const contDiff_id).differentiable
      one_ne_zero z).hasDerivAt)
  exact he

theorem DH_spec (h : Complete α J) (hj : 1 ≤ j) (hj' : j ≤ J) (b z x : ℝ) :
    HasDerivAt (fun y => hE α b y j x) (DH α b z j x) z := by
  simp only [DH_apply _ _ _ hj, hE_apply α b _ hj]
  exact hP_field_chain α z hj (DL_spec h hj hj' b z x)

theorem DH_conv (h : Complete α J) (hj : 1 ≤ j) (hj' : j ≤ J)
    {k : ℝ → ℝ} (hk : Half k) (b z x : ℝ) :
    HasDerivAt (fun t => conv k (hE α b t j) x) (conv k (DH α b z j) x) z := by
  have hi : Integrable (fun y => k (x-y)) := hk.den.int.comp_sub_left x
  have he (f : ℝ →ᵇ ℝ) := mul_bdd_int hi (hk.bm f)
  let s := (((row α j).u + (row α j).v : ℕ) : ℝ) / 2
  obtain ⟨A,hA⟩ := (isCompact_closedBall z 1).exists_bound_of_continuousOn
    ((rowC1 h hj hj' (B := fun _ => b) (Z := id)
      contDiff_const contDiff_id).continuous_deriv le_rfl).continuousOn
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t y => k (x-y) * hE α b t j y) (F' := fun t y => k (x-y) * DH α b t j y)
    (μ := volume) (Metric.closedBall_mem_nhds z zero_lt_one)
    (Eventually.of_forall fun t => (he (hE α b t j)).aestronglyMeasurable)
    (he (hE α b z j)) (he (DH α b z j)).aestronglyMeasurable
    (Eventually.of_forall ?_) (hi.norm.mul_const (2*A+s))
    (Eventually.of_forall fun y t _ => (DH_spec h hj hj' b t y).const_mul _)).2
  intro y t ht
  rw [norm_mul, DH_apply _ _ _ hj]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (norm_nonneg _)
  · rw [norm_mul,Real.norm_of_nonneg (qP_nonneg _ _ _ _)]
    exact mul_le_mul (qP_le_two _ _ hj _) (((DL α b t j).norm_coe_le_norm y).trans (hA t ht))
      (norm_nonneg _) (by norm_num)
  · exact (Real.norm_eq_abs _).le.trans (dz_bound _ _ _ _)

#print axioms DH_conv
end XXZ.AnnalsGibbs.TBA.Plane.Direct
