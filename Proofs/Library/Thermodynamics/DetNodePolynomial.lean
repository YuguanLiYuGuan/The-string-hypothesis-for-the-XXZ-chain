import XXZ.PhaseFourDetNodeFrame

/-! Step 61 (14) at half filling. Since the second polynomial has
degree less than k, the correction to its top coefficient vanishes.
Both factors are ordinary coefficient arrays in this case. -/
noncomputable section
open Complex Polynomial
namespace XXZ.Step65.Orbits.Nodes
open Step37 FcWronskian Step60.Fusion Step61.Orbit Step61.Chart Step61.Site Step61.Auxiliary
variable {n m d k : ℕ}

def lower (x : Fin k → ℂ) : ℂ[X] := ((degreeLTEquiv ℂ k).symm x).val

theorem lower_degree (x : Fin k → ℂ) : (lower x).degree < k :=
  mem_degreeLT.mp ((degreeLTEquiv ℂ k).symm x).property

theorem lower_low (x : Fin k → ℂ) (j : Fin k) : (lower x).coeff j.val = x j :=
  congrFun ((degreeLTEquiv ℂ k).apply_symm_apply x) j

theorem lower_coeff (x : Fin k → ℂ) (j : ℕ) :
    (lower x).coeff j = if h : j<k then x ⟨j,h⟩ else 0 := by
  split
  · exact lower_low x ⟨j,by assumption⟩
  exact ((degree_lt_iff_coeff_zero _ _).mp (lower_degree x)) _ (by omega)

theorem monic_shift (x v : Fin k → ℂ) (t : ℂ) :
    Step61.Chart.monic (x+t • v) = Step61.Chart.monic x + C t * lower v := by
  ext j
  by_cases hj : j<k
  · simp [monic_coeff,coeff_C_mul,lower_coeff,hj]
  simp [monic_coeff,coeff_C_mul,lower_coeff,hj]

theorem lower_shift (x v : Fin k → ℂ) (t : ℂ) :
    lower (x+t • v) = lower x + C t * lower v := by
  ext j
  by_cases hj : j<k <;> simp [lower_coeff,coeff_C_mul,hj]

theorem first_eq (x : Values k 0) :
    first x = Step61.Chart.monic (x ∘ Sum.inl) := by
  ext j
  simp only [Step61.Auxiliary.first_coeff,Step61.Chart.monic_coeff]
  by_cases hj : j<k
  · simp [Step61.Auxiliary.P,hj]
  by_cases he : j=k
  · simp [Step61.Auxiliary.P,he]
  simp [Step61.Auxiliary.P,hj,he]

theorem second_eq (x : Values k 0) :
    second Step61.Auxiliary.ordinary x = lower (x ∘ Sum.inr) := by
  ext j
  rw [Step61.Auxiliary.second_coeff,lower_coeff]
  rcases lt_trichotomy j k with hj|hj|hj
  · simp [Step61.Auxiliary.S,hj,hj.ne]
  · simp [Step61.Auxiliary.S,hj]
  simp [Step61.Auxiliary.S,hj.not_gt,hj.ne']

def sign (d : ℕ) := -(-1:ℂ)^d

theorem sign_norm (d : ℕ) : ‖sign d‖ = 1 := by simp [sign]

theorem companion_half (hm : 0 < m) (hk : k*m ≤ n) (d : ℕ) (x : Param n m k 0) :
    companion d x = C (sign d) * lower (x.2.1 ∘ Sum.inr) := by
  let V := C (sign d)*lower (x.2.1 ∘ Sum.inr)
  have hv : V.degree < k := small_mul_left (lower_degree _) _
  have ht : (Step61.Chart.monic x.1).natDegree + k*(orbitLambda m d).natDegree = n := by
    rw [(monic_degree _).2,(lambda_lead hm d).2];omega
  have hz : (Step61.Chart.monic x.1 * V.comp (orbitLambda m d)).coeff n = 0 := by
    have hq := top_comp (monic_degree x.1).1 (lambda_lead hm d).1 (lambda_pos hm d) k
      (natDegree_le_of_degree_le hv.le)
    rw [ht] at hq
    rw [hq]
    exact (degree_lt_iff_coeff_zero _ _).mp hv k le_rfl
  rw [companion_eq hm (Nat.zero_le _),centerV,restore,fixCoeff,second_eq]
  simp only [Nat.zero_mul,Nat.sub_zero]
  change V-C ((Step61.Chart.monic x.1*V.comp (orbitLambda m d)).coeff n) * _ = _
  rw [hz,map_zero,zero_mul,sub_zero]

end XXZ.Step65.Orbits.Nodes

end

/-! Expand the unscaled coordinate map to first order in a line.
The complete quadratic identity gives the derivative without
comparing any norms of evaluation and interpolation matrices. -/
noncomputable section
open Complex Polynomial
namespace XXZ.Step65.Orbits.Nodes
open Step37 FcWronskian Step60.Fusion Step61.Orbit Step61.Chart Step61.Site Step61.Auxiliary
variable {n m d k : ℕ}

theorem raw_low (w : Normal n m k 0) (d : ℕ) (x : Param n m k 0) :
    baseRaw w d (angle d m,x) = low n
      (q0 d x + leftMap w x.2.2) (t0 d (angle d m) x + rightMap w x.2.2) := by
  rw [baseRaw,raw,valueCast_coord]
  simp only [qMove,tMove,map_one,one_mul,Nat.sub_zero,Nat.add_zero]
  funext i
  rcases i with j|j
  · rfl
  simp [low,coord,j.isLt.ne]

def leftChange (v : Param n m k 0) := lower (v.2.1 ∘ Sum.inl)
def rightChange (d : ℕ) (v : Param n m k 0) := C (sign d)*lower (v.2.1 ∘ Sum.inr)
def moved (d : ℕ) (x v : Param n m k 0) (P G : ℂ[X]) :=
  lower v.1 * P.comp (orbitLambda m d) + Step61.Chart.monic x.1 * G.comp (orbitLambda m d)

theorem product_line (R r P G Z L b : ℂ[X]) (t : ℂ) :
    (R+C t*r)*(P+C t*G).comp Z + (L+t • b) =
      (R*P.comp Z + L) + C t*(r*P.comp Z+R*G.comp Z+b) + C (t^2)*(r*G.comp Z) := by
  rw [add_comp,mul_comp,C_comp,smul_eq_C_mul,map_pow]
  ring

theorem low_line (n : ℕ) (A B U V M N : ℂ[X]) :
    HasDerivAt (fun t : ℂ => low n (A+C t*U+C (t^2)*M) (B+C t*V+C (t^2)*N))
      (low n U V) 0 := by
  have he (t : ℂ) :
      low n (A+C t*U+C (t^2)*M) (B+C t*V+C (t^2)*N) =
        (low n A B+t • low n U V) + (t^2) • low n M N := by
    funext i
    rcases i with j|j <;> simp only [low,coeff_C_mul,coeff_add,Sum.elim_inl,Sum.elim_inr,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  simp_rw [he]
  have h := (line_has_deriv (low n A B) (low n U V)).add
    (((hasDerivAt_id' (0:ℂ)).pow 2).smul_const (low n M N))
  simp at h
  exact h

set_option maxHeartbeats 500000 in
theorem raw_derivative (hm : 0 < m) (hk : k*m ≤ n) (d : ℕ)
    (w : Normal n m k 0) (x v : Param n m k 0) :
    Jac.partialMap (baseRaw w d) (angle d m,x) v =
    low n (moved d x v (first x.2.1) (leftChange v) + leftMap w v.2.2)
      (moved d x v (companion d x) (rightChange d v) + rightMap w v.2.2) := by
  have hd := (Jac.partial_has (baseRaw_at w hm d x)).comp_hasDerivAt_of_eq
    (0:ℂ) (line_has_deriv x v) (by simp)
  apply hd.unique
  have h1 (t : ℂ) : first (x+t • v).2.1 = first x.2.1+C t*leftChange v := by
    rw [first_eq,first_eq,leftChange]
    exact monic_shift _ _ _
  have h2 (t : ℂ) : companion d (x+t • v) = companion d x+C t*rightChange d v := by
    rw [companion_half hm hk,companion_half hm hk,rightChange]
    change C _ * lower ((x.2.1 ∘ Sum.inr)+t • (v.2.1 ∘ Sum.inr)) = _
    rw [lower_shift];ring
  have hc (y : Param n m k 0) : v0 d (angle d m) y = companion d y := rfl
  simp only [Function.comp_def,raw_low,q0,t0,hc,h1,h2,
    moved]
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,map_add,map_smul,
    monic_shift]
  simp_rw [product_line]
  exact low_line _ _ _ _ _ _ _

end XXZ.Step65.Orbits.Nodes
