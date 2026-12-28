import InsRankPhysical

/-! The iterated integrals for the physical block kernels. The Riesz
representative at the left end uses InnerProductSpace.toDual_symm_apply
and L2.inner_def (leanprover-community/mathlib4 v4.36.0, Apache-2.0,
fc4f59e577feb1a4956671bc04ac18aaaf8cd842). The powers in the middle
and on the right are written as successive row integrals. -/
noncomputable section
open MeasureTheory
namespace XXZ.AnnalsGibbs.Original.Insertion
open Product
set_option maxHeartbeats 950000
variable {d e : ℕ} {F : H} {f : Triple → ℂ}

def leftVector (Δ : ℝ) (w : Params) (p : ℕ) : H :=
  (InnerProductSpace.toDual ℂ H).symm ((pairLeft w).comp (pairStep Δ w ^ p))

def leftDensity (Δ : ℝ) (w : Params) (p : ℕ) (s : Triple) :=
  (starRingEnd ℂ) (leftVector Δ w p s)

def rows (Δ : ℝ) (w : Params) (n : ℕ) (f : Triple → ℂ) : Triple → ℂ :=
  (row w.1 Δ w.2)^[n] f

def rightDensity (Δ : ℝ) (w : Params) (q : ℕ) :=
  rows Δ w q (fun s => (rightWeight s : ℂ))

def blockRow (Δ : ℝ) (w : Params) (X : Physical d) (f : Triple → ℂ) (s : Triple) : ℂ :=
  ∫ r, kernel (physical d) X w.1 w.2 Δ (s,r) * f r ∂siteLaw

theorem leftDensity_memLp (Δ : ℝ) (w : Params) (p : ℕ) :
    MemLp (leftDensity Δ w p) 2 siteLaw :=
  (Lp.memLp (leftVector Δ w p)).star

theorem left_pair (Δ : ℝ) (w : Params) (p : ℕ) (hf : ⇑F =ᵐ[siteLaw] f) :
    pairLeft w ((pairStep Δ w ^ p) F) = ∫ s, leftDensity Δ w p s * f s ∂siteLaw := by
  change ((pairLeft w).comp (pairStep Δ w ^ p)) F = _
  rw [← InnerProductSpace.toDual_symm_apply (x := F)
    (y := (pairLeft w).comp (pairStep Δ w ^ p)), L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf] with s hs
  rw [RCLike.inner_apply',hs]
  rfl

theorem rows_ae (Δ : ℝ) (w : Params) (n : ℕ) (hf : ⇑F =ᵐ[siteLaw] f) :
    ⇑((pairStep Δ w ^ n) F) =ᵐ[siteLaw] rows Δ w n f := by
  induction n with
  | zero => simpa [rows] using hf
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,rows,Function.iterate_succ_apply']
    exact (oneStep_ae w.1 Δ w.2 _).trans (row_congr w.1 Δ w.2 ih)

theorem rightDensity_ae (Δ : ℝ) (w : Params) (q : ℕ) :
    ⇑((pairStep Δ w ^ q) rightEnd) =ᵐ[siteLaw] rightDensity Δ w q :=
  rows_ae Δ w q rightEnd_ae

theorem blockRow_ae (Δ : ℝ) (w : Params) (X : Physical d) (hf : ⇑F =ᵐ[siteLaw] f) :
    ⇑(physicalOp Δ w X F) =ᵐ[siteLaw] blockRow Δ w X f := by
  filter_upwards [operator_ae (physical d) X w.1 w.2 Δ F] with s hs
  refine hs.trans (integral_congr_ae ?_)
  filter_upwards [hf] with r hr
  exact congrArg (kernel (physical d) X w.1 w.2 Δ (s,r) * ·) hr

theorem block_integrable (Δ : ℝ) (w : Params) (p : ℕ) (X : Physical d)
    (hf : ⇑F =ᵐ[siteLaw] f) :
    Integrable (fun a : Triple × Triple =>
      leftDensity Δ w p a.1 * (kernel (physical d) X w.1 w.2 Δ a * f a.2))
      (siteLaw.prod siteLaw) := by
  have hr := HilbertSchmidt.memLp_prod_mul (leftDensity_memLp Δ w p) ((memLp_congr_ae hf).mp (Lp.memLp F))
  have hi := hr.integrable_mul (kernel_L2 (physical d) X w.1 w.2 Δ)
  exact hi.congr (.of_forall fun a => by simp only [Pi.mul_apply]; ring)

theorem block_integral (Δ : ℝ) (w : Params) (p : ℕ) (X : Physical d)
    (hf : ⇑F =ᵐ[siteLaw] f) :
    pairLeft w ((pairStep Δ w ^ p) (physicalOp Δ w X F)) =
      ∫ a : Triple × Triple, leftDensity Δ w p a.1 *
        (kernel (physical d) X w.1 w.2 Δ a * f a.2) ∂siteLaw.prod siteLaw := by
  rw [left_pair Δ w p (blockRow_ae Δ w X hf),integral_prod _ (block_integrable Δ w p X hf)]
  simp only [blockRow,integral_const_mul]

/-- The right insertion is propagated through m ordinary links. When
the two intervals have one shared exterior site the iterate is empty. -/
def afterBlock (Δ : ℝ) (w : Params) (m q : ℕ) (Y : Physical e) :=
  rows Δ w m (blockRow Δ w Y (rightDensity Δ w q))

theorem afterBlock_ae (Δ : ℝ) (w : Params) (m q : ℕ) (Y : Physical e) :
    ⇑((pairStep Δ w ^ m) (physicalOp Δ w Y ((pairStep Δ w ^ q) rightEnd))) =ᵐ[siteLaw]
      afterBlock Δ w m q Y :=
  rows_ae Δ w m (blockRow_ae Δ w Y (rightDensity_ae Δ w q))

theorem one_integral (Δ : ℝ) (w : Params) (p q : ℕ) (X : Physical d) :
    pairLeft w ((pairStep Δ w ^ p) (physicalOp Δ w X ((pairStep Δ w ^ q) rightEnd))) =
      ∫ s, leftDensity Δ w p s * (∫ r, kernel (physical d) X w.1 w.2 Δ (s,r) *
        rightDensity Δ w q r ∂siteLaw) ∂siteLaw :=
  left_pair Δ w p (blockRow_ae Δ w X (rightDensity_ae Δ w q))

theorem two_integral (Δ : ℝ) (w : Params) (p m q : ℕ) (X : Physical d) (Y : Physical e) :
    pairLeft w ((pairStep Δ w ^ p) (physicalOp Δ w X ((pairStep Δ w ^ m)
      (physicalOp Δ w Y ((pairStep Δ w ^ q) rightEnd))))) =
      ∫ s, leftDensity Δ w p s * (∫ r, kernel (physical d) X w.1 w.2 Δ (s,r) *
        afterBlock Δ w m q Y r ∂siteLaw) ∂siteLaw :=
  left_pair Δ w p (blockRow_ae Δ w X (afterBlock_ae Δ w m q Y))

theorem shared_site_integral (Δ : ℝ) (w : Params) (p q : ℕ) (X : Physical d) (Y : Physical e) :
    pairLeft w ((pairStep Δ w ^ p) (physicalOp Δ w X
      (physicalOp Δ w Y ((pairStep Δ w ^ q) rightEnd)))) =
      ∫ s, leftDensity Δ w p s * (∫ r, kernel (physical d) X w.1 w.2 Δ (s,r) *
        (∫ v, kernel (physical e) Y w.1 w.2 Δ (r,v) *
          rightDensity Δ w q v ∂siteLaw) ∂siteLaw) ∂siteLaw :=
  left_pair Δ w p (blockRow_ae Δ w X (blockRow_ae Δ w Y (rightDensity_ae Δ w q)))

#print axioms block_integrable
#print axioms block_integral
#print axioms one_integral
#print axioms two_integral
#print axioms shared_site_integral
end XXZ.AnnalsGibbs.Original.Insertion
end
