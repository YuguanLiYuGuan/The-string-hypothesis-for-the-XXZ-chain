import StringsIX.ClusterIXRank

/-! Factorization across one gap. Replacing the power by a rank-one
operator kills the determinant exactly. We keep only one power-error
factor in each term of the determinant bound. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Centered.Cluster
open Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1200000
variable {n d e m p q k : ℕ} {C D γ : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {F : Transfer E}

theorem entry_bound (a : E →L[ℂ] ℂ) (A : E →L[ℂ] E) (x : E) {L : ℝ}
    (hA : ‖A‖ ≤ L) : ‖a (A x)‖ ≤ ‖a‖ * (L * ‖x‖) :=
  (a.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    ((A.le_opNorm _).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))) (norm_nonneg _))

theorem product_diff (a b c d : ℂ) :
    ‖a*b-c*d‖ ≤ ‖a-c‖*‖b‖ + ‖c‖*‖b-d‖ := by
  rw [show a*b-c*d = (a-c)*b + c*(b-d) by ring,← norm_mul,← norm_mul]
  exact norm_add_le _ _

theorem product_error (h : Estimates F C γ) (hm : m ≤ n)
    (a b : E →L[ℂ] ℂ) (x y : E) :
    ‖a ((F.T^n) x) * b ((F.T^n) y) - a (F.P x) * b (F.P y)‖ ≤
      2*C^2 * ‖a‖ * ‖b‖ * ‖x‖ * ‖y‖ * Real.exp (-γ*m) := by
  have hc := h.nonneg
  refine (product_diff _ _ _ _).trans ?_
  have he (a : E →L[ℂ] ℂ) (x : E) :
      ‖a ((F.T^n) x) - a (F.P x)‖ ≤ ‖a‖ * (C*Real.exp (-γ*m)*‖x‖) := by
    rw [←map_sub,←sub_apply]
    exact entry_bound _ _ _ (h.gap_le hm)
  exact (add_le_add
    (mul_le_mul (he a x) (entry_bound b _ y (h.powers n)) (norm_nonneg _) (by positivity))
    (mul_le_mul (entry_bound a _ x h.projection) (he b y) (norm_nonneg _) (by positivity))).trans_eq
      (by ring)

theorem determinant (h : Estimates F C γ) (hm : m ≤ n)
    (a b : E →L[ℂ] ℂ) (x y : E) :
    ‖a ((F.T^n) x)*b ((F.T^n) y) - a ((F.T^n) y)*b ((F.T^n) x)‖ ≤
      4*C^2 * ‖a‖ * ‖b‖ * ‖x‖ * ‖y‖ * Real.exp (-γ*m) := by
  have he := product_error h hm a b x y
  have hf := product_error h hm a b y x
  rw [rank_cancel h.rank a b y x,norm_sub_rev] at hf
  exact (norm_sub_le_norm_sub_add_norm_sub _ (a (F.P x)*b (F.P y)) _).trans
    ((add_le_add he hf).trans_eq (by ring))

/-- Numerators, with p exterior sites on the left and q on the right. -/
def single (F : Transfer E) (p q : ℕ) (A : E →L[ℂ] E) :=
  F.left ((F.T^p) (A ((F.T^q) F.right)))

def double (F : Transfer E) (p n q : ℕ) (A B : E →L[ℂ] E) :=
  F.left ((F.T^p) (A ((F.T^n) (B ((F.T^q) F.right)))))

theorem determinant_insert (h : Estimates F C γ) (p d n e q : ℕ)
    (hm : m ≤ n) (A B : E →L[ℂ] E) :
    ‖double F p n q A B * factor F (p+d+n+e+q) -
      single F p (n+e+q) A * single F (p+d+n) q B‖ ≤
      4*C^10 * ‖A‖ * ‖B‖ * Real.exp (-γ*m) := by
  have hc := h.nonneg
  let a := (F.left.comp (F.T^p)).comp A
  let b := F.left.comp (F.T^(p+d))
  let x := B ((F.T^q) F.right)
  let y := (F.T^(e+q)) F.right
  have ha : ‖a‖ ≤ (C*C)*‖A‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul h.left (h.powers p) (norm_nonneg _) hc)) (norm_nonneg _))
  have hb : ‖b‖ ≤ C*C := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul h.left (h.powers _) (norm_nonneg _) hc)
  have hx : ‖x‖ ≤ ‖B‖*(C*C) := (B.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (((F.T^q).le_opNorm _).trans
      (mul_le_mul (h.powers q) h.right (norm_nonneg _) hc)) (norm_nonneg _))
  have hy : ‖y‖ ≤ C*C := ((F.T^(e+q)).le_opNorm _).trans
    (mul_le_mul (h.powers _) h.right (norm_nonneg _) hc)
  have hd := determinant h hm a b x y
  have hu : double F p n q A B = a ((F.T^n) x) := rfl
  have hv : factor F (p+d+n+e+q) = b ((F.T^n) y) := by
    rw [factor,show p+d+n+e+q = (p+d)+(n+(e+q)) by omega,
      pow_add,pow_add F.T n]
    rfl
  have hw : single F p (n+e+q) A = a ((F.T^n) y) := by
    rw [single,Nat.add_assoc n e q,pow_add]
    rfl
  have hz : single F (p+d+n) q B = b ((F.T^n) x) := by
    rw [single,pow_add F.T (p+d)]
    rfl
  rw [hu,hv,hw,hz]
  refine hd.trans ?_
  calc
    _ ≤ 4*C^2 * (C*C*‖A‖) * (C*C) * (‖B‖*(C*C)) * (C*C) * Real.exp (-γ*m) := by
      gcongr
    _ = _ := by ring

theorem scaled_det (a b c z : ℂ) :
    (a/z - b/z * (c/z)) = (a*z - b*c)*(z⁻¹)^2 := by
  by_cases h : z=0
  · simp [h]
  field_simp

theorem two_error (h : Estimates F C γ) (p d n e q : ℕ)
    (hm : m ≤ n) (A B : E →L[ℂ] E) :
    let z := factor F (p+d+n+e+q)
    ‖double F p n q A B / z - single F p (n+e+q) A / z * (single F (p+d+n) q B / z)‖ ≤
      4*C^12 * ‖A‖ * ‖B‖ * Real.exp (-γ*m) := by
  have hc := h.nonneg
  intro z
  rw [scaled_det,norm_mul,norm_pow]
  exact (mul_le_mul (determinant_insert h p d n e q hm A B)
    (pow_le_pow_left₀ (norm_nonneg _) (h.normal _) 2) (by positivity) (by positivity)).trans_eq
    (by ring)

#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.entry_bound
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.product_diff
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.product_error
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.determinant
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.determinant_insert
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.scaled_det
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.two_error
end XXZ.AnnalsGibbs.Gibbs.Centered.Cluster
end
