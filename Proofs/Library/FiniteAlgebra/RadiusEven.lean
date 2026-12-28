import XXZ.PhaseThreeRadiusOdd
/-! Even-row estimates in ../lean/XXZ/ (4.19). SparseFourAngularDefect,
    FusionPhysicalEvenHolePair and StepElevenTransfer lines 485–562,
    StepElevenNarrow, StepNineTight.near_endpointTight, and
    StepElevenEvenRowsBound through uniform_budgetNineEleven. -/
noncomputable section
namespace XXZ.SparseFourAngularDefect

/-- The two fused values and the divided-difference identity at reciprocal holes. -/
structure HoleRows (a z σ θ₁ θ₂ l₁ l₂ D : ℂ) : Prop where
  first : l₁ = (1 + a) * (θ₁*z - σ)
  second : l₂ = (1 + a⁻¹) * (θ₂*z⁻¹ - σ)
  difference : l₁ - l₂ = (a - a⁻¹) * D

/-- The quotient by `1+a` disappears after the two reciprocal values are combined. -/
theorem HoleRows.reciprocal_sum {a z σ θ₁ θ₂ l₁ l₂ D : ℂ}
    (h : HoleRows a z σ θ₁ θ₂ l₁ l₂ D) (ha : a ≠ 0) (hu : 1+a ≠ 0) :
    θ₁*z + θ₂*z⁻¹ - 2*σ = l₂ + (a-1)/a*D := by
  have h₁ := h.first
  have h₂ := h.second
  have hD := h.difference
  have key : (1+a)*(θ₁*z + θ₂*z⁻¹ - 2*σ - (l₂+(a-1)/a*D)) = 0 := by
    generalize z⁻¹ = w at h₂ ⊢
    field_simp [ha] at h₂ hD ⊢
    linear_combination -a*h₁ + hD - a*h₂
  exact sub_eq_zero.mp (mul_eq_zero.mp key |>.resolve_left hu)

private theorem norm_le_four {z σ x y : ℂ} {η ε : ℝ}
    (hs : ‖σ‖ = 1) (hx : ‖x-1‖ ≤ η) (hy : ‖y-1‖ ≤ η)
    (hη : η ≤ 1/8) (hε : ε ≤ 1/8) (h : ‖x*z+y*z⁻¹-2*σ‖ ≤ ε) :
    ‖z‖ ≤ 4 := by
  by_cases hi : 1 ≤ ‖z‖
  · have hinv : ‖z⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hi
    have xn : 1-η ≤ ‖x‖ := by
      have ht := norm_sub_norm_le (1:ℂ) x
      rw [norm_one, norm_sub_rev] at ht
      linarith
    have yn : ‖y‖ ≤ 1+η := by
      have ht := norm_sub_norm_le y (1:ℂ)
      rw [norm_one] at ht
      linarith
    have tr : ‖x*z‖ ≤ ε+2+‖y‖*‖z⁻¹‖ := by
      calc
        ‖x*z‖ = ‖(x*z+y*z⁻¹-2*σ)+2*σ-y*z⁻¹‖ := by congr 1; ring
        _ ≤ ‖(x*z+y*z⁻¹-2*σ)+2*σ‖ + ‖y*z⁻¹‖ := norm_sub_le ..
        _ ≤ (‖x*z+y*z⁻¹-2*σ‖ + ‖2*σ‖) + ‖y*z⁻¹‖ :=
          add_le_add_left (norm_add_le ..) _
        _ ≤ ε+2+‖y‖*‖z⁻¹‖ := by simp only [norm_mul, Complex.norm_two,hs,mul_one]; linarith
    rw [norm_mul] at tr
    have up := mul_le_mul_of_nonneg_left hinv (norm_nonneg y)
    have lo := mul_le_mul_of_nonneg_right (show 7/8 ≤ ‖x‖ by linarith) (norm_nonneg z)
    linarith
  · linarith [lt_of_not_ge hi]

/-- Inexact reciprocal values close to a sign give a small squared distance
to this sign, uniformly in both the number of holes and their separation. -/
theorem norm_sub_sign_sq {z σ θ₁ θ₂ : ℂ} {η ε : ℝ} (hz : z ≠ 0)
    (hsq : σ^2 = 1) (hσ : ‖σ‖=1) (h₁ : ‖θ₁-1‖ ≤ η) (h₂ : ‖θ₂-1‖ ≤ η)
    (hη : η ≤ 1/8) (hε : ε ≤ 1/8) (h : ‖θ₁*z+θ₂*z⁻¹-2*σ‖ ≤ ε) :
    ‖z-σ‖^2 ≤ 4*(ε+8*η) := by
  have hη₀ := (norm_nonneg _).trans h₁
  have hi := norm_le_four hσ h₁ h₂ hη hε h
  have h' : ‖θ₂*z⁻¹+θ₁*(z⁻¹)⁻¹-2*σ‖ ≤ ε := by simpa only [inv_inv,add_comm] using h
  have hj := norm_le_four hσ h₂ h₁ hη hε h'
  have nr : ‖z+z⁻¹-2*σ‖ ≤ ε+8*η := by
    calc
      ‖z+z⁻¹-2*σ‖ =
          ‖(θ₁*z+θ₂*z⁻¹-2*σ)-(θ₁-1)*z-(θ₂-1)*z⁻¹‖ := by congr 1; ring
      _ ≤ ‖(θ₁*z+θ₂*z⁻¹-2*σ)-(θ₁-1)*z‖+‖(θ₂-1)*z⁻¹‖ := norm_sub_le ..
      _ ≤ (‖θ₁*z+θ₂*z⁻¹-2*σ‖+‖(θ₁-1)*z‖)+‖(θ₂-1)*z⁻¹‖ :=
        add_le_add_left (norm_sub_le ..) _
      _ ≤ ε+8*η := by
        simp only [norm_mul]
        linarith only [h, mul_le_mul h₁ hi (norm_nonneg _) hη₀,
          mul_le_mul h₂ hj (norm_nonneg _) hη₀]
  have key : (z-σ)^2 = z*(z+z⁻¹-2*σ) := by
    calc
      _ = z*z+σ^2-2*z*σ := by ring
      _ = _ := by rw [hsq]; field_simp [hz]
  calc
    ‖z-σ‖^2 = ‖z‖*‖z+z⁻¹-2*σ‖ := by rw [← norm_pow,key,norm_mul]
    _ ≤ 4*(ε+8*η) := mul_le_mul hi nr (norm_nonneg _) (by norm_num)

/-- A bound on the value at the inverse hole and on the divided difference
controls the square of the angular residual without a factor `1/‖1+a‖`. -/
theorem HoleRows.norm_sub_sign_sq {a z σ θ₁ θ₂ l₁ l₂ D : ℂ} {η ε A δ : ℝ}
    (h : HoleRows a z σ θ₁ θ₂ l₁ l₂ D) (ha : a ≠ 0) (hu : 1+a ≠ 0)
    (hz : z ≠ 0) (hsq : σ^2 = 1) (hσ : ‖σ‖=1)
    (h₁ : ‖θ₁-1‖ ≤ η) (h₂ : ‖θ₂-1‖ ≤ η) (hη : η ≤ 1/8)
    (hl : ‖l₂‖ ≤ ε) (hd : ‖D‖ ≤ δ) (hr : ‖(a-1)/a‖ ≤ A)
    (hsmall : ε+A*δ ≤ 1/8) : ‖z-σ‖^2 ≤ 4*(ε+A*δ+8*η) := by
  apply XXZ.SparseFourAngularDefect.norm_sub_sign_sq hz hsq hσ h₁ h₂ hη hsmall
  rw [h.reciprocal_sum ha hu]
  apply (norm_add_le ..).trans
  rw [norm_mul]
  exact add_le_add hl (mul_le_mul hr hd (norm_nonneg _) ((norm_nonneg _).trans hr))

end XXZ.SparseFourAngularDefect
end
noncomputable section
open Polynomial Complex Set Metric
namespace XXZ.FusionPhysicalEvenHolePair
open FusionPhysicalShallowShift (Layers)
open FusionPhysicalRowInduction (Source Active)
open FusionPhysicalAngularInverse (Angular logarithm)
open FusionPhysicalSmallerEndpoint (d)
open FusionPhysicalMarkedGrid (target)
open FusionPhysicalAnnulus (U)
open FusionPhysicalInteriorDegrees (H)
open FusionPhysicalLayerConstant (eta)
open FusionPhysicalAngularDifference (difference frequency negative)
open FusionPhysicalHoleCoincidence (PhysicalHoles)
open FusionPhysicalPriorRow (Prior)
open FusionAngularInverse (Shell phase)
open FusionPhysicalPositiveEndpoint (G)
open SparseFourAngularDefect (HoleRows)
open FusionWronskianNormalized (rev_eval)

def g (L j:ℕ) (q:ℂ) (xs:Layers) (A P:ℂ[X]) (a:ℂ) := G L (j+2) q xs A P a-(1+a)

def theta (L j:ℕ) (q:ℂ) (xs:Layers) (A P:ℂ[X]) (σ a:ℂ) :=
  σ*negative L j q xs A P a/(target q (j+1) xs*(1+a))

def power (L j:ℕ) (q:ℂ) (xs:Layers) (J:ℂ[X]) (a:ℂ) :=
  (phase (logarithm L (j+1) q xs J) a)^(d q (j+1) xs)

private theorem inverse_power (L j:ℕ) (q:ℂ) (xs:Layers) (J:ℂ[X]) (a:ℂ) :
    power L j q xs J a⁻¹=(power L j q xs J a)⁻¹ := by
  unfold power phase
  rw [inv_inv,←inv_pow,mul_inv_rev,←Complex.exp_neg,neg_sub,mul_comm]

theorem minus_one (L j:ℕ) (q:ℂ) (xs:Layers) (J:ℂ[X]) :
    phase (logarithm L (j+1) q xs J) (-1)= -1 ∧
    power L j q xs J (-1)=(-1)^(d q (j+1) xs) := by simp [power,phase]

private theorem mirror {L k:ℕ} {q a:ℂ} {xs:Layers} {A P K:ℂ[X]} {s ε:ℝ}
    (row:FusionPhysicalInteriorBound.PhysicalRow L k q A P xs s ε)
    (holes:PhysicalHoles k q A P xs s K) (na:a≠0) (h:K.eval a=0) : K.eval a⁻¹=0 := by
  obtain ⟨K',_,mon,_,roots,_,_,rev,_⟩:=FusionWronskianNormalized.normalized row
  have eq:K=K':=by
    have one:=(IsAlgClosed.splits K).eq_prod_roots
    have two:=(IsAlgClosed.splits K').eq_prod_roots
    rw [holes.monic.leadingCoeff,map_one,one_mul,holes.complete] at one
    rw [mon.leadingCoeff,map_one,one_mul,roots] at two
    exact one.trans two.symm
  subst K'
  have law:=congrArg (Polynomial.eval a) rev
  rw [rev_eval _ na,eval_neg,h,neg_zero] at law
  exact (mul_eq_zero.mp law).resolve_left (pow_ne_zero _ na)

private theorem value {L j:ℕ} {q a:ℂ} {xs:Layers} {A P J:ℂ[X]}
    (h:difference L j q xs A P J a=0) :
    G L (j+2) q xs A P a=power L j q xs J a/target q (j+1) xs*negative L j q xs A P a := by
  simpa only [difference,frequency,power,FusionPhysicalTerminalRelation.target_eq,sub_eq_zero] using h
/-- True transfer equations at a complete fused root and its reciprocal.
The coefficient tau is the physical layer product, with no choice of sign. -/
theorem rowsEleven {L j:ℕ} {q a:ℂ} {xs:Layers} {A P J K:ℂ[X]} {R:ℝ} {e:ℂ→ℂ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (later:Active xs (j+3)) (prior:Prior L (j+1) q A xs (1/R) J e)
    (active:0<d q (j+1) xs) (ang:Angular L (j+1) q A xs J)
    (holes:PhysicalHoles (j+2) q A P xs (1/R) K) (lo:1/4≤‖a‖) (hi:‖a‖≤4)
    (root:K.eval a=0) (away:1+a≠0) (σ:ℂ) :
    let f:=g L j q xs A P
    let t:=theta L j q xs A P σ
    HoleRows a (power L j q xs J a) σ (t a) (t a⁻¹) (σ*f a) (σ*f a⁻¹)
      (σ*dslope f a⁻¹ a) := by
  have pos:0<‖a‖:=by linarith
  have na:=norm_pos_iff.mp pos
  have il:1/4≤‖a⁻¹‖:=by rw [norm_inv,←one_div,le_div_iff₀ pos];linarith
  have ih:‖a⁻¹‖≤4:=by rw [norm_inv,←one_div,div_le_iff₀ pos];linarith
  have row:=XXZ.FusionPhysicalAllRows.allEleven src nq large thin later (j+2) (by omega)
  have ir:=mirror row holes na root
  have v:=value (XXZ.FusionPhysicalAngularDifference.hole_fixedEleven src nq large thin prior active ang holes lo hi root)
  have w:=value (XXZ.FusionPhysicalAngularDifference.hole_fixedEleven src nq large thin prior active ang holes il ih ir)
  have nt:=mul_ne_zero (FusionPhysicalMarkedGrid.nonzero src ((j+1:ℕ):ℤ))
    (FusionPhysicalMarkedGrid.nonzero src (((j+1:ℕ):ℤ)+2))
  change target q (j+1) xs≠0 at nt
  have iv:1+a⁻¹≠0:=by intro eq;apply away;field_simp [na] at eq;linear_combination eq
  have scalar (u τ σ c z:ℂ) (nu:u≠0) (nt:τ≠0) : σ*(z/τ*c-u)=u*(σ*c/(τ*u)*z-σ) := by field_simp [nu,nt]
  constructor
  · dsimp only [g,theta]
    rw [v];exact scalar _ _ _ _ _ away nt
  · dsimp only [g,theta]
    rw [w,inverse_power];exact scalar _ _ _ _ _ iv nt
  · have eq:=sub_smul_dslope (g L j q xs A P) a⁻¹ a
    simp only [smul_eq_mul] at eq
    linear_combination -σ*eq
/-- The physical positive endpoint is present even if the two selected
polynomials vanish there. Its value determines the phase of the target. -/
theorem anchorEleven {L j:ℕ} {q:ℂ} {xs:Layers} {A P J K:ℂ[X]} {R s:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (ang:Angular L (j+1) q A xs J) (holes:PhysicalHoles (j+2) q A P xs s K) :
    target q (j+1) xs*G L (j+2) q xs A P 1=negative L j q xs A P 1 := by
  have eq:=value (XXZ.FusionPhysicalAngularDifference.at_holeEleven src nq large thin ang holes
    (y:=1) (by norm_num [Shell]) holes.positive_endpoint)
  have nt:=mul_ne_zero (FusionPhysicalMarkedGrid.nonzero src ((j+1:ℕ):ℤ))
    (FusionPhysicalMarkedGrid.nonzero src (((j+1:ℕ):ℤ)+2))
  change target q (j+1) xs≠0 at nt
  simp only [power,phase,inv_one,sub_self,Complex.exp_zero,one_mul,one_pow,one_div] at eq
  rw [eq,mul_inv_cancel_left₀ nt]
/-- On the fixed annulus, the two values of a holomorphic function
give a bounded quotient even when they approach the fixed point -1. -/
theorem quotient_bound {f:ℂ→ℂ} {a:ℂ} {M:ℝ} (reg:DifferentiableOn ℂ f FusionAnnularRemainder.annulus)
    (bound:∀y:ℂ,1/4≤‖y‖ → ‖y‖≤4 → ‖f y‖≤M)
    (lo:1/4≤‖a‖) (hi:‖a‖≤4) (away:1+a≠0) :
    ‖(f a-f a⁻¹)/(1+a)‖≤32*M := by
  have pos:0<‖a‖:=by linarith
  have na:=norm_pos_iff.mp pos
  have il:1/4≤‖a⁻¹‖:=by rw [norm_inv,←one_div,le_div_iff₀ pos];linarith
  have ih:‖a⁻¹‖≤4:=by rw [norm_inv,←one_div,div_le_iff₀ pos];linarith
  have v:=bound a lo hi
  have w:=bound a⁻¹ il ih
  have nn:0≤M:=(norm_nonneg _).trans v
  rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr away)]
  by_cases far:1/16≤‖1+a‖
  · have b:=mul_le_mul_of_nonneg_left far nn
    linarith [norm_sub_le (f a) (f a⁻¹)]
  by_cases zero:M=0
  · have v':f a=0:=norm_eq_zero.mp (by linarith [norm_nonneg (f a)])
    have w':f a⁻¹=0:=norm_eq_zero.mp (by linarith [norm_nonneg (f a⁻¹)])
    simp [zero,v',w']
  have mp:0<M:=lt_of_le_of_ne nn (Ne.symm zero)
  have rel:‖a-(-1)‖=‖1+a‖:=by rw [sub_neg_eq_add,add_comm]
  have al:15/16<‖a‖:=by
    have h:=norm_sub_norm_le (-1:ℂ) a
    rw [norm_neg,norm_one,norm_sub_rev,rel] at h
    linarith
  have ah:‖a‖<17/16:=by
    have h:=norm_sub_norm_le a (-1:ℂ)
    rw [norm_neg,norm_one,rel] at h
    linarith
  have invbound:‖a⁻¹‖≤2:=by rw [norm_inv,←one_div,div_le_iff₀ pos];linarith
  have factor:(a-a⁻¹)=(1+a)*(1-a⁻¹):=by field_simp [na];ring
  have near:‖a-a⁻¹‖≤3*‖1+a‖:=by
    rw [factor,norm_mul,mul_comm]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    linarith [norm_sub_le (1:ℂ) a⁻¹,norm_one (α:=ℂ)]
  have zone {y:ℂ} (hy:y∈ball a (1/2)) : 1/4<‖y‖ ∧ ‖y‖<4 := by
    rw [mem_ball,dist_eq_norm] at hy
    have m:=norm_sub_norm_le a y
    rw [norm_sub_rev] at m
    constructor <;> linarith [norm_sub_norm_le y a]
  have hd:DifferentiableOn ℂ f (ball a (1/2)):=by
    apply reg.mono
    intro y hy
    have h:=zone hy
    simpa [FusionAnnularRemainder.annulus,mem_ball,mem_closedBall] using And.intro h.2 h.1
  have hm:MapsTo f (ball a (1/2)) (ball (f a) (3*M)):=by
    intro y hy
    obtain ⟨t,u⟩:=zone hy
    rw [mem_ball,dist_eq_norm]
    linarith [norm_sub_le (f y) (f a),bound y t.le u.le]
  have inside:a⁻¹∈ball a (1/2):=by rw [mem_ball,dist_eq_norm,norm_sub_rev];linarith
  have eq:=Complex.dist_le_div_mul_dist_of_mapsTo_ball hd (hm.mono_right ball_subset_closedBall) inside
  rw [dist_eq_norm,dist_eq_norm,norm_sub_rev (f a⁻¹),norm_sub_rev a⁻¹] at eq
  nlinarith only [mul_le_mul_of_nonneg_left near nn,eq,mul_nonneg nn (norm_nonneg (1+a))]

theorem degree_le (q:ℂ) (j:ℕ) (xs:Layers) : d q (j+1) xs≤H j xs :=
  FusionPhysicalPreviousLayer.controls_degree q j xs
theorem tau_boundNineEleven {L j:ℕ} {q:ℂ} {xs:Layers} {A P J K:ℂ[X]} {R s:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (small:744*XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q≤1) (later:Active xs (j+3)) (ev:Even (j+2))
    (ang:Angular L (j+1) q A xs J) (holes:PhysicalHoles (j+2) q A P xs s K) :
    let eg:=StepElevenEndpoint.loss (XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q) (H (j+2) xs)
    let ec:=StepElevenEndpoint.loss (XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q) (H j xs)
    ‖target q (j+1) xs-1‖*(2-eg)≤ec+eg := by
  have eq:=XXZ.FusionPhysicalEvenHolePair.anchorEleven src nq large thin ang holes
  obtain ⟨eg,ec⟩:=XXZ.FusionPhysicalAngularDifference.endsSharp XXZ.StepElevenProduct.improved (y:=1) src nq large thin small later
    (by norm_num) (by norm_num)
  simp only [U,ite_eq_left ev,eval_add,eval_X,eval_one,one_add_one_eq_two] at eg ec
  let t:=target q (j+1) xs
  let v:=G L (j+2) q xs A P 1
  let w:=negative L j q xs A P 1
  have vnorm:2-StepElevenEndpoint.loss (XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q) (H (j+2) xs)≤‖v‖:=by
    have low:=norm_sub_norm_le (2:ℂ) v
    rw [Complex.norm_two,norm_sub_rev] at low
    linarith
  have ident:(t-1)*v=w-v:=by dsimp only [t,v,w];rw [sub_mul,eq,one_mul]
  have upper:‖(t-1)*v‖≤StepElevenEndpoint.loss (XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q) (H j xs)+StepElevenEndpoint.loss (XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q) (H (j+2) xs):=by
    rw [ident,show w-v=(w-2)-(v-2) by ring]
    exact (norm_sub_le _ _).trans (add_le_add ec eg)
  rw [norm_mul] at upper
  exact (mul_le_mul_of_nonneg_left vnorm (norm_nonneg (t-1))).trans upper
theorem g_boundNineEleven {L j:ℕ} {q:ℂ} {xs:Layers} {A P:ℂ[X]} {R:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (small:744*XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q≤1) (later:Active xs (j+3)) (ev:Even (j+2))
    (y:ℂ) (lo:1/4≤‖y‖) (hi:‖y‖≤4) :
    ‖g L j q xs A P y‖≤StepElevenEndpoint.loss (XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q) (H (j+2) xs) := by
  simpa only [g,U,ite_eq_left ev,eval_add,eval_X,eval_one,add_comm y (1:ℂ)] using
    (XXZ.FusionPhysicalAngularDifference.endsSharp XXZ.StepElevenProduct.improved src nq large thin small later lo hi).1
theorem sum_boundNineEleven {L j:ℕ} {q a σ:ℂ} {xs:Layers} {A P J K:ℂ[X]} {R:ℝ} {e:ℂ→ℂ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (small:744*XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q≤1) (later:Active xs (j+3)) (ev:Even (j+2))
    (prior:Prior L (j+1) q A xs (1/R) J e) (active:0<d q (j+1) xs) (ang:Angular L (j+1) q A xs J)
    (holes:PhysicalHoles (j+2) q A P xs (1/R) K) (lo:1/4≤‖a‖) (hi:‖a‖≤4)
    (root:K.eval a=0) (away:1+a≠0) (unit:‖σ‖=1) :
    let z:=power L j q xs J a
    let t:=theta L j q xs A P σ
    ‖t a*z+t a⁻¹*z⁻¹-2*σ‖≤33*(StepElevenEndpoint.loss (XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q) (H (j+2) xs)) := by
  let f:=g L j q xs A P
  have pos:0<‖a‖:=by linarith
  have na:=norm_pos_iff.mp pos
  have il:1/4≤‖a⁻¹‖:=by rw [norm_inv,←one_div,le_div_iff₀ pos];linarith
  have ih:‖a⁻¹‖≤4:=by rw [norm_inv,←one_div,div_le_iff₀ pos];linarith
  have regF:DifferentiableOn ℂ f FusionAnnularRemainder.annulus :=
    (XXZ.FusionPhysicalPositiveEndpoint.regularEleven (j:=j+2) src nq large thin).1.sub
      ((differentiable_const (1:ℂ)).add differentiable_id).differentiableOn
  have b:=XXZ.FusionPhysicalEvenHolePair.g_boundNineEleven src nq large thin small later ev
  have qb:=quotient_bound (f:=f) regF b lo hi away
  have rows':=XXZ.FusionPhysicalEvenHolePair.rowsEleven src nq large thin later prior active ang holes lo hi root away σ
  have sq:=rows'.reciprocal_sum na away
  have ds:=sub_smul_dslope f a⁻¹ a
  simp only [smul_eq_mul] at ds
  have factor:(a-1)/a=(a-a⁻¹)/(1+a):=by field_simp [na,away];ring
  have eq:(a-1)/a*(σ*dslope f a⁻¹ a)=σ*((f a-f a⁻¹)/(1+a)):=by rw [factor,←ds];ring
  change ‖_‖≤_
  rw [sq,eq,←mul_add,norm_mul,unit,one_mul]
  have sum:= (norm_add_le (f a⁻¹) ((f a-f a⁻¹)/(1+a))).trans (add_le_add (b a⁻¹ il ih) qb)
  exact sum.trans_eq (by ring)
theorem theta_boundNineEleven {L j:ℕ} {q a σ:ℂ} {xs:Layers} {A P:ℂ[X]} {R:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (small:744*XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q≤1) (later:Active xs (j+3)) (ev:Even (j+2)) (lo:1/4≤‖a‖) (hi:‖a‖≤4)
    (away:1+a≠0) (unit:‖σ‖=1) :
    let τ:=target q (j+1) xs
    ‖theta L j q xs A P σ a-1‖*‖τ‖≤StepElevenEndpoint.loss (XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q) (H j xs)/‖1+a‖+‖σ-τ‖ := by
  let c:=negative L j q xs A P a
  let τ:=target q (j+1) xs
  have nt:τ≠0:=mul_ne_zero (FusionPhysicalMarkedGrid.nonzero src _) (FusionPhysicalMarkedGrid.nonzero src _)
  have eq:(theta L j q xs A P σ a-1)*τ=σ*((c-(1+a))/(1+a))+(σ-τ):=by
    have scalar (t u σ c:ℂ) (nt:t≠0) (nu:u≠0) : (σ*c/(t*u)-1)*t=σ*((c-u)/u)+(σ-t) := by field_simp [nt,nu];ring
    exact scalar τ (1+a) σ c nt away
  have cb:‖c-(1+a)‖≤StepElevenEndpoint.loss (XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q) (H j xs):=by
    simpa only [c,U,ite_eq_left ev,eval_add,eval_X,eval_one,add_comm a (1:ℂ)] using
      (XXZ.FusionPhysicalAngularDifference.endsSharp XXZ.StepElevenProduct.improved src nq large thin small later lo hi).2
  change ‖_‖*‖τ‖≤_
  rw [←norm_mul,eq]
  apply (norm_add_le _ _).trans
  rw [norm_mul,unit,one_mul,norm_div]
  exact add_le_add_left (div_le_div_of_nonneg_right cb (norm_nonneg _)) _
end XXZ.FusionPhysicalEvenHolePair
end
noncomputable section
open Polynomial Complex
namespace XXZ.FusionPhysicalEvenGridOccupation
def centers (k:ℕ) : Finset ℂ := insert (-1) (nthRootsFinset k (1:ℂ))

theorem doubled {k:ℕ} (kp:0<k) {a:ℂ} (mem:a∈centers k) : a^(2*k)=1 := by
  rcases Finset.mem_insert.mp mem with rfl|mem
  · rw [pow_mul];norm_num
  · rw [Nat.mul_comm,pow_mul,(mem_nthRootsFinset kp _).mp mem,one_pow]
end XXZ.FusionPhysicalEvenGridOccupation
end
noncomputable section
open Polynomial
namespace XXZ.FusionPhysicalEvenHeight
open FusionPhysicalRowInduction (Source Active)
open FusionPhysicalShallowShift (Layers)
open FusionPhysicalInteriorDegrees (H)
open FusionPhysicalLayerConstant (eta)
open FusionPhysicalHoleCoincidence (PhysicalHoles)
open FusionPhysicalPriorRow (Prior)
open FusionPhysicalAngularInverse (Angular logarithm)
open FusionAngularInverse (phase)
open FusionPhysicalEvenGridOccupation (centers)
open FusionPhysicalSmallerEndpoint (d)
/-- On a nonterminal even fusion row the highest Baxter mark alone contributes
at least two to H. The terminal parity comes from the actual fused polynomial. -/
theorem two_leEleven {L k:ℕ} {q:ℂ} {A P:ℂ[X]} {xs:Layers} {R:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (later:Active xs (k+1)) (ev:Even k) : 2≤H k xs := by
  obtain ⟨D,_,evenD,top,⟨a,ha,hit⟩,_⟩:=
    XXZ.FusionPhysicalTerminalHole.exists_terminalEleven src nq large thin
  obtain ⟨b,hb,low⟩:=later
  have upper:=top b hb
  obtain ⟨u,hu⟩:=evenD
  obtain ⟨v,hv⟩:=ev
  have gap:k+2≤D:=by omega
  let weight (c : ℤ × ℂ) := min 4 (c.1-(k:ℤ)+1).toNat
  have high:2≤weight a:=by dsimp [weight];omega
  exact high.trans (List.le_sum_of_mem (List.mem_map_of_mem (f:=weight) ha))
theorem four_leTightEleven {L j:ℕ} {q:ℂ} {A P:ℂ[X]} {xs:Layers} {R:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (later:Active xs (j+3)) (ev:Even (j+2)) : 4≤H j xs := by
  obtain ⟨D,_,evenD,top,⟨a,ha,hit⟩,_⟩:=
    XXZ.FusionPhysicalTerminalHole.exists_terminalEleven src nq large thin
  obtain ⟨b,hb,low⟩:=later
  have upper:=top b hb
  obtain ⟨u,hu⟩:=evenD
  obtain ⟨v,hv⟩:=ev
  have gap:j+4≤D:=by omega
  let weight (c : ℤ × ℂ) := min 4 (c.1-(j:ℤ)+1).toNat
  have high:4≤weight a:=by dsimp [weight];omega
  exact high.trans (List.le_sum_of_mem (List.mem_map_of_mem (f:=weight) ha))
end XXZ.FusionPhysicalEvenHeight
end
noncomputable section
open Polynomial Complex
namespace XXZ.FusionPhysicalEvenHeight
open FusionPhysicalShallowShift (Layers)
open FusionPhysicalRowInduction (Source Active)
open FusionPhysicalAngularInverse (Angular logarithm)
open FusionPhysicalSmallerEndpoint (d)
open FusionPhysicalMarkedGrid (target)
open FusionPhysicalInteriorDegrees (H)
open FusionPhysicalLayerConstant (eta)
open FusionPhysicalHoleCoincidence (PhysicalHoles)
open FusionPhysicalPriorRow (Prior)
open FusionAngularInverse (Shell phase)
open FusionPhysicalEvenGridOccupation (centers)
open FusionPhysicalEvenHolePair (power theta)
private theorem near_endpointTight {l:ℂ→ℂ} {a:ℂ} (small:FusionAngularInverse.SmallLog l) (sh:Shell a) :
    ‖phase l a+1‖≤2*‖1+a‖ := by
  have h:=FusionAngularInverse.chord small sh (show Shell (-1) by norm_num [Shell])
  have fixed:phase l (-1)= -1:=by simp [phase]
  rw [fixed,sub_self,sub_zero,sub_neg_eq_add] at h
  have tri:=norm_add_le (phase l a-a) (a+1)
  rw [show phase l a-a+(a+1)=phase l a+1 by ring,add_comm a 1] at tri
  rw [add_comm a 1] at h
  linarith [norm_nonneg (1+a)]
private theorem unitGridEleven {F:ℂ} {k:ℕ} (kp:0<k) (near:‖F^k-1‖≤1/52) :
    ∃ζ:ℂ,ζ^k=1 ∧ ‖F-ζ‖≤1/(32*(k:ℝ)) := by
  have kr:0<(k:ℝ):=by exact_mod_cast kp
  have kl:1≤(k:ℝ):=by exact_mod_cast kp
  let z:=F^k
  have err:‖z-1‖≤1/52:=near
  have nz:z≠0:=by intro a; rw [a,zero_sub,norm_neg,norm_one] at err;linarith
  have fb:‖F‖≤53/52:=by
    by_contra! bad
    have a:=pow_le_pow_right₀ (show 1≤‖F‖ by linarith) kp
    rw [pow_one,←norm_pow] at a
    have b:=norm_sub_norm_le (F^k) (1:ℂ)
    rw [norm_one] at b
    linarith only [bad,near,a,b]
  have hl:=Complex.norm_log_one_add_half_le_self (err.trans (by norm_num))
  rw [show 1+(z-1)=z by ring] at hl
  let w:= -Complex.log z/(k:ℂ)
  have wn:‖w‖=‖Complex.log z‖/(k:ℝ):=by simp [w]
  have ws:‖w‖≤(3/104)/(k:ℝ):=by
    rw [wn]
    apply div_le_div_of_nonneg_right _ kr.le
    linarith only [hl,err]
  have wt:‖w‖≤1/32:=by
    apply ws.trans
    rw [div_le_iff₀ kr]
    linarith only [kl]
  have we:‖Complex.exp w-1‖≤33/32*‖w‖:=by
    have a:=Complex.norm_exp_sub_one_sub_id_le (wt.trans (by norm_num))
    have b:=norm_sub_norm_le (Complex.exp w-1) w
    nlinarith only [a,b,mul_le_mul_of_nonneg_right wt (norm_nonneg w)]
  refine ⟨F*Complex.exp w,?_,?_⟩
  · have kc:(k:ℂ)≠0:=by exact_mod_cast kp.ne'
    have ex:(k:ℂ)*w= -Complex.log z:=by dsimp [w];field_simp
    rw [mul_pow,←Complex.exp_nat_mul,ex,Complex.exp_neg,Complex.exp_log nz]
    exact mul_inv_cancel₀ nz
  · rw [show F-F*Complex.exp w= -(F*(Complex.exp w-1)) by ring,norm_neg,norm_mul]
    apply (mul_le_mul fb (we.trans (mul_le_mul_of_nonneg_left ws (by norm_num)))
      (norm_nonneg _) (by norm_num)).trans
    rw [←mul_div_assoc,←mul_div_assoc,show 1/(32*(k:ℝ))=(1/32)/(k:ℝ) by ring]
    exact div_le_div_of_nonneg_right (by norm_num) kr.le

open FusionPhysicalEvenGridOccupation (doubled)
private theorem cellsEleven {F:ℂ} {k:ℕ} (kp:0<k) {b:ℝ} (bu:b≤1/128)
    (loc:‖F+1‖≤2*b/k ∨ ‖F^k-1‖≤1/52) :
    ∃!c:centers k,‖F-c.val‖≤1/(32*(k:ℝ)) := by
  classical
  have kr:0<(k:ℝ):=by exact_mod_cast kp
  have exists_c:∃c:centers k,‖F-c.val‖≤1/(32*(k:ℝ)):=by
    rcases loc with e|near
    · refine ⟨⟨-1,Finset.mem_insert_self ..⟩,?_⟩
      change ‖F-(-1)‖≤_
      rw [sub_neg_eq_add]
      apply e.trans
      rw [div_le_div_iff₀ kr (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_right bu kr.le,kr]
    obtain ⟨ω,pw,fw⟩:=unitGridEleven kp near
    exact ⟨⟨ω,Finset.mem_insert_of_mem ((mem_nthRootsFinset kp _).mpr pw)⟩,fw⟩
  obtain ⟨c,hc⟩:=exists_c
  refine ⟨c,hc,?_⟩
  intro a ha
  apply Subtype.ext
  have pk:0<2*k:=by omega
  have powc:=doubled kp c.property
  apply FusionPhysicalOddAngularZeros.unique_target pk ((doubled kp a.property).trans powc.symm)
    (by rw [Complex.norm_eq_one_of_pow_eq_one powc pk.ne'];norm_num) (F:=F)
  · convert ha using 1; push_cast; ring
  · convert hc using 1; push_cast; ring

set_option maxHeartbeats 1800000 in
theorem refined_cellsEleven {L j:ℕ} {q:ℂ} {A P K:ℂ[X]} {xs:Layers} {R:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (small:744*XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q≤1)
    (later:Active xs (j+3)) (ev:Even (j+2))
    (holes:PhysicalHoles (j+2) q A P xs (1/R) K) :
    ∃J:ℂ[X],∃E:ℂ→ℂ,Prior L (j+1) q A xs (1/R) J E ∧ Angular L (j+1) q A xs J ∧
      ∀a∈K.roots, let k:=d q (j+1) xs
        ∃!c:centers k,‖phase (logarithm L (j+1) q xs J) a-c.val‖≤1/(32*(k:ℝ)) := by
  obtain ⟨J,E,pr,ang⟩:=XXZ.FusionPhysicalAngularInverse.allEleven src nq large thin later (j+1) (by omega)
  let h:=H (j+2) xs
  let k:=d q (j+1) xs
  let D:=H j xs
  let b:ℝ:=1/128
  let e:=XXZ.FusionPhysicalLayerConstant.etaNineEleven XXZ.StepElevenProduct.improved R q
  have bp:0<b:=by norm_num [b]
  have bu:b≤1/128:=le_rfl
  have en:0≤e:=Real.sqrt_nonneg _
  have es:e≤1/744:=by dsimp [e];linarith
  have sq:=pow_le_pow_left₀ en es 2
  let τ:=target q (j+1) xs
  have hp:2≤h:=XXZ.FusionPhysicalEvenHeight.two_leEleven src nq large thin later ev
  have d4:4≤D:=XXZ.FusionPhysicalEvenHeight.four_leTightEleven src nq large thin later ev
  have hd:h≤k:=by
    change H (j+2) xs≤d q (j+1) xs
    rw [←FusionPhysicalReciprocalRatio.exponent]
    change H (j+1+1) xs≤H (j+1) xs
    rw [FusionPhysicalReciprocalRatio.exponent q (j+1+1) xs]
    exact FusionPhysicalEvenHolePair.degree_le q (j+1) xs
  have dk:k≤D:=FusionPhysicalEvenHolePair.degree_le q j xs
  have kp:0<k:=by omega
  have kr:0<(k:ℝ):=by exact_mod_cast kp
  have eg:=StepElevenEndpoint.loss_small en small (show 1≤h by omega)
  have pay:(k:ℝ)*StepElevenEndpoint.loss e D ≤ e^2/1000:=by
    rw [StepElevenEndpoint.loss,ite_eq_right (by omega:D≠1)]
    have hx:(k:ℝ)≤2^D:=by exact_mod_cast dk.trans (Nat.lt_two_pow_self (n:=D)).le
    calc
      _ ≤ (2:ℝ)^D*(2*e)^D:=mul_le_mul_of_nonneg_right hx (by positivity)
      _ = (4*e)^D:=by rw [←mul_pow];ring
      _ ≤ (4*e)^4:=pow_le_pow_of_le_one (by positivity) (by linarith) d4
      _ ≤ e^2/1000:=by nlinarith only [mul_le_mul_of_nonneg_right sq (sq_nonneg e),sq_nonneg e]
  have ec:StepElevenEndpoint.loss e D ≤ e^2/1000:=by
    have s:0≤StepElevenEndpoint.loss e D:=by unfold StepElevenEndpoint.loss;split <;> positivity
    have k1:(1:ℝ)≤k:=by exact_mod_cast kp
    exact (le_mul_of_one_le_left s k1).trans pay
  have τclose:‖τ-1‖≤3*e^2:=by
    have est:=XXZ.FusionPhysicalEvenHolePair.tau_boundNineEleven src nq large thin small later ev ang holes
    change ‖τ-1‖*(2-StepElevenEndpoint.loss e h)≤StepElevenEndpoint.loss e D+StepElevenEndpoint.loss e h at est
    have low:19/10≤2-StepElevenEndpoint.loss e h:=by linarith only [eg,sq]
    linarith only [est,eg,ec,sq_nonneg e,mul_le_mul_of_nonneg_left low (norm_nonneg (τ-1))]
  have half:9/10≤‖τ‖:=by
    have t:=norm_sub_norm_le (1:ℂ) τ
    rw [norm_one,norm_sub_rev] at t
    linarith
  refine ⟨J,E,pr,ang,?_⟩
  intro a root
  apply cellsEleven kp bu
  let F:=phase (logarithm L (j+1) q xs J) a
  let z:=power L j q xs J a
  let θ:=theta L j q xs A P 1
  change ‖F+1‖≤2*b/k ∨ ‖z-1‖≤1/52
  obtain ⟨al,au⟩:=XXZ.FusionPhysicalInteriorHoleLocation.allNineEleven XXZ.StepElevenProduct.improved src nq large thin small holes a root
  have sh:Shell a:=⟨by linarith,by linarith⟩
  have ap:0<‖a‖:=by linarith
  have na:=norm_pos_iff.mp ap
  by_cases far:b≤(k:ℝ)*‖1+a‖
  · right
    have away:1+a≠0:=by intro eq;rw [eq,norm_zero,mul_zero] at far;linarith
    have away':1+a⁻¹≠0:=by intro eq;apply away;field_simp [na] at eq;linear_combination eq
    have divnorm:‖1+a⁻¹‖=‖1+a‖/‖a‖:=by rw [←norm_div,show (1+a)/a=1+a⁻¹ by field_simp [na];ring]
    have invlo:1/4≤‖a⁻¹‖:=by rw [norm_inv,←one_div,le_div_iff₀ ap];linarith
    have invhi:‖a⁻¹‖≤4:=by rw [norm_inv,←one_div,div_le_iff₀ ap];linarith
    let strong:=StepElevenEndpoint.loss e D
    have divstrong:strong/‖1+a‖≤e^2/5:=by
      rw [div_le_iff₀ (norm_pos_iff.mpr away)]
      apply le_of_mul_le_mul_left _ kr
      change 1/128≤_ at far
      dsimp only [strong]
      nlinarith only [pay,mul_le_mul_of_nonneg_left far (sq_nonneg e),sq_nonneg e]
    have both {w:ℂ} (lo:1/4≤‖w‖) (hi:‖w‖≤4) (nw:1+w≠0) (raw:strong/‖1+w‖≤2*(e^2/5)) :
        ‖θ w-1‖≤4*e^2:=by
      have bd:=XXZ.FusionPhysicalEvenHolePair.theta_boundNineEleven src nq large thin small later ev lo hi nw (σ:=1) (by simp)
      change ‖θ w-1‖*‖τ‖≤ strong/‖1+w‖+‖1-τ‖ at bd
      rw [norm_sub_rev (1:ℂ) τ] at bd
      nlinarith only [mul_le_mul_of_nonneg_left half (norm_nonneg (θ w-1)),bd,raw,τclose,sq_nonneg e]
    have c1:=both (w:=a) (by linarith) (by linarith) away (by nlinarith only [divstrong,sq_nonneg e])
    have c2:=both (w:=a⁻¹) invlo invhi away' (by
      rw [divnorm,div_div_eq_mul_div,show strong*‖a‖/‖1+a‖=strong/‖1+a‖*‖a‖ by ring]
      exact (mul_le_mul divstrong (show ‖a‖≤2 by linarith) (norm_nonneg _) (by positivity)).trans_eq (by ring))
    have sum:=XXZ.FusionPhysicalEvenHolePair.sum_boundNineEleven src nq large thin small later ev pr kp ang holes
      (by linarith : 1/4≤‖a‖) (by linarith) (isRoot_of_mem_roots root) away (σ:=1) (by simp)
    have s0:‖θ a*z+θ a⁻¹*z⁻¹-2*(1:ℂ)‖≤165*e^2:=by
      change ‖θ a*z+θ a⁻¹*z⁻¹-2*(1:ℂ)‖≤33*StepElevenEndpoint.loss e h at sum
      linarith only [eg,sum]
    have nz:z≠0:=pow_ne_zero _ (mul_ne_zero na (Complex.exp_ne_zero _))
    have err:=SparseFourAngularDefect.norm_sub_sign_sq nz (by norm_num : (1:ℂ)^2=1) (by simp)
      c1 c2 (by linarith) (by linarith) s0
    have zn:‖z‖≤11/10:=by
      have t:=norm_sub_norm_le z (1:ℂ)
      rw [norm_one] at t
      nlinarith only [t,err,sq,sq_nonneg (‖z-1‖-1/10)]
    have id:(z-1)^2=z*(θ a*z+θ a⁻¹*z⁻¹-2*(1:ℂ))-(θ a-1)*z^2-(θ a⁻¹-1):=by
      field_simp [nz];ring
    apply le_of_sq_le_sq _ (by norm_num)
    rw [←norm_pow,id]
    apply (norm_sub_le ..).trans
    apply (add_le_add (norm_sub_le ..) c2).trans
    rw [norm_mul,norm_mul,norm_pow]
    have a1:=mul_le_mul zn s0 (norm_nonneg _) (by norm_num)
    have a2:=mul_le_mul c1 (pow_le_pow_left₀ (norm_nonneg _) zn 2) (by positivity) (by positivity)
    linarith only [a1,a2,sq]
  · left
    have ep:=near_endpointTight ang.1 sh
    change ‖F+1‖≤2*‖1+a‖ at ep
    rw [le_div_iff₀ kr]
    nlinarith only [far,mul_le_mul_of_nonneg_right ep kr.le]
end XXZ.FusionPhysicalEvenHeight
end
noncomputable section
open Polynomial
namespace XXZ.FusionPhysicalEvenHeight
open FusionPhysicalRowInduction (Source Active)
open FusionPhysicalShallowShift (Layers)
open FusionPhysicalInteriorDegrees (H)
open FusionPhysicalLayerConstant (eta)
open FusionPhysicalHoleCoincidence (PhysicalHoles)
open FusionPhysicalPriorRow (Prior)
open FusionPhysicalAngularInverse (Angular logarithm)
open FusionAngularInverse (phase)
open FusionPhysicalEvenGridOccupation (centers)
open FusionPhysicalSmallerEndpoint (d)
/-- The same disk as for odd rows suffices at every nonterminal even row. -/
theorem uniform_budgetNineEleven {L j:ℕ} {q:ℂ} {A P K:ℂ[X]} {xs:Layers}
    (src:Source L q A P xs) (nq:q≠0) (size:‖q‖≤1/4294967296)
    (later:Active xs (j+3)) (ev:Even (j+2))
    (holes:PhysicalHoles (j+2) q A P xs (1/256) K) :
    ∃J:ℂ[X],∃E:ℂ→ℂ,Prior L (j+1) q A xs (1/256) J E ∧ Angular L (j+1) q A xs J ∧
      ∀a∈K.roots, let k:=d q (j+1) xs
        ∃!c:centers k,‖phase (logarithm L (j+1) q xs J) a-c.val‖≤1/(32*(k:ℝ)) := by
  obtain ⟨thin,small⟩:=XXZ.FusionPhysicalWiderBudget.tightNineEleven size
  exact XXZ.FusionPhysicalEvenHeight.refined_cellsEleven src nq (by norm_num) thin small later ev holes
end XXZ.FusionPhysicalEvenHeight
end
