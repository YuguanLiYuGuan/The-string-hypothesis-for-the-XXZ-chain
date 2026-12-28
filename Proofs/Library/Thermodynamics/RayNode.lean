import XXZ.PhaseFourPoleLimit
import XXZ.PhaseFourSpecialInputs
import XXZ.PhaseFourRayRoots

/-! The endpoint term in step 60, norm (1), divided by D n².
Here X=2 cos(πa) throughout. -/
noncomputable section
open Filter Real Finset
open scoped Topology
namespace XXZ.Step70.Poles
open Arithmetic Arithmetic.Near PhaseThreeCount Step65.Angle
variable {s n : ℕ} {x : ℝ}
def endpointPower (n : ℕ) : ℤ :=
  ((n:ℤ)^2 -2*n-1)*n.centralBinom+4^n

theorem endpoint_tendsto :
    Tendsto (fun n : ℕ => (endpointPower n:ℝ)/W n) atTop (𝓝 1) := by
  have hi : Tendsto (fun n : ℕ => 1/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have he : Tendsto (fun n : ℕ => 5/√(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hs : Tendsto (fun n : ℕ => (4:ℝ)^n/W n) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a:=fun n : ℕ => 5/√(n:ℝ)) ?_ he
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hc := Nat.centralBinom_pos n
    rw [W_eq,Real.norm_eq_abs,abs_of_pos (by positivity)]
    apply (div_le_iff₀ (by positivity)).mpr
    apply (Step64.Angles.four_le hn).trans
    have hu : (n:ℝ) ≤ (n:ℝ)^2 := le_self_pow₀ (by exact_mod_cast hn) (by decide)
    field_simp
    nlinarith [sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)]
  have ht := (((tendsto_const_nhds (x:=(1:ℝ))).sub (hi.const_mul 2)).sub (hi.pow 2)).add hs
  simp only [mul_zero,zero_pow (by decide : 2 ≠ 0),sub_zero,add_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hc := Nat.centralBinom_pos n
  rw [W_eq,endpointPower]
  push_cast
  field_simp

theorem sine_nonzero {a : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1) :
    0 < sin (π*a) :=
  sin_pos_of_pos_of_lt_pi (mul_pos pi_pos ha.1) (mul_lt_of_lt_one_right pi_pos ha.2)

theorem log_end {a : ℝ} (ha : a ∈ Set.Ioo (0:ℝ) 1) :
    log |(2*point a)^2-4| = log 4 + 2*log (sin (π*a)) := by
  have hh : (2*point a)^2-4 = -(4 * sin (π*a)^2) := by
    unfold point
    linear_combination 4*sin_sq_add_cos_sq (π*a)
  have hs := sine_nonzero ha
  rw [hh,abs_neg,abs_of_pos (by positivity),log_mul (by norm_num) (by positivity),log_pow]
  norm_num

theorem endpoint_value {u : ℕ → ℝ} {j : ℕ → ℕ} {a : ℝ}
    (hj : Tendsto j atTop atTop) (hu : Tendsto u atTop (𝓝 a)) (ha : a ∈ Set.Ioo (0:ℝ) 1) :
    Tendsto (fun i => (endpointPower (j i):ℝ)/W (j i) *
      (log |(2*point (u i))^2-4| - log 4)) atTop (𝓝 (2*log (sin (π*a)))) := by
  have ht := (Real.continuous_sin.continuousAt.tendsto.comp (hu.const_mul π)).log (sine_nonzero ha).ne'
  have hm := (endpoint_tendsto.comp hj).mul (ht.const_mul 2)
  rw [one_mul] at hm
  apply hm.congr'
  filter_upwards [hu.eventually (Ioo_mem_nhds ha.1 ha.2)] with i hi
  rw [log_end hi,add_sub_cancel_left]
  rfl

end XXZ.Step70.Poles
end

/-! Sum the endpoint orders in step 60, isotropic (1). First
derive the identity for every truncated range j ≤ n. -/
noncomputable section
open Polynomial Complex Matrix Filter Finset
open scoped Topology
namespace XXZ.Step65.Ray
open Step33 Step37 Step37.FcWronskian Step61.Site Step61.Fixed.Comparison
variable {n : ℕ}
open Step60.Fusion Step61.Orbit Step61.Specialize Step70.Poles PhaseThreeCount Det
variable {m d : ℕ}

def contribution (n j : ℕ) : ℤ := j*(2*(n:ℤ)-j-1)

theorem partial_sum (hj : d ≤ n) :
    ∑ k ∈ range (d+1), (Angle.dimension n k:ℤ)*contribution n k =
      (contribution n d - d)*((2*n).choose d:ℤ) +
        2 * ∑ k ∈ range d, ((2*n).choose k:ℤ) := by
  induction d with
  | zero => simp [contribution]
  | succ j ih =>
    have hh := congrArg (Nat.cast : ℕ → ℤ) (Angle.dim_add hj)
    simp only [Angle.prev, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel,
      Nat.cast_add] at hh
    have hc := congrArg (Nat.cast : ℕ → ℤ) (Nat.choose_succ_right_eq (2*n) j)
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by omega)] at hc
    push_cast at hc
    rw [sum_range_succ,ih (by omega),sum_range_succ,contribution,contribution]
    push_cast
    linear_combination
      ((j+1:ℤ)*(2*n-(j+1)-1))*hh + hc

theorem endpoint (n : ℕ) :
    ∑ k ∈ range (n+1), (Angle.dimension n k:ℤ)*contribution n k = endpointPower n := by
  have hh := congrArg (Nat.cast : ℕ → ℤ) (Angle.total_half n)
  push_cast at hh
  rw [partial_sum le_rfl,contribution,endpointPower]
  change (_ : ℤ) * n.centralBinom + _ = _
  linear_combination hh

theorem levels {k : Word n → ℕ} (hk : ∀ i, k i ≤ n)
    (hc : ∀ j, j ≤ n → (univ.filter (fun i => k i = j)).card = Angle.dimension n j) :
    ∑ i, ((k i * (2*n-k i-1):ℕ):ℤ) = endpointPower n := by
  by_cases hn : n = 0
  · subst n
    simp [endpointPower,Nat.centralBinom]
  have h : ∀ i ∈ univ, k i ∈ range (n+1) :=
    fun i _ => mem_range.mpr (Nat.lt_succ_of_le (hk i))
  rw [←sum_fiberwise_of_maps_to' h (fun j => ((j*(2*n-j-1):ℕ):ℤ)),←endpoint]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j ≤ n := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [sum_const,nsmul_eq_mul,hc j hj',Nat.cast_mul,Nat.cast_sub (by omega),
      Nat.cast_sub (by omega),contribution]
  push_cast
  rfl

end XXZ.Step65.Ray
end

/-! The orders in the η coordinate for the norm of the Jacobian.
At η=0, X-2 vanishes to order two. -/
noncomputable section
open Polynomial Complex Matrix Filter Finset
open scoped Topology
namespace XXZ.Step65.Ray
open Step33 Step37 Step37.FcWronskian Step61.Site Step61.Fixed.Comparison
variable {n : ℕ}
open Step60.Fusion Step61.Orbit Step61.Specialize Step70.Poles PhaseThreeCount Det
variable {m d : ℕ}
variable {α : ℂ} {H N : ℂ → FcMat n} {w : Word n → ℂ → Index n → ℂ}

theorem frame_order (hN : RealAction jdet N)
    (hh : ∀ᶠ z in 𝓝 α, IsUnit (H z).det)
    (hw : ∀ i, Coordinates α (fun z j => H z j i) (w i))
    {j : Word n → ℤ}
    (hj : ∀ i, meromorphicOrderAt (fun z => (J (cosh z) (w i z)).det) α = j i) :
    meromorphicOrderAt (fun z => (N z).det) α = ((∑ i, j i : ℤ):WithTop ℤ) := by
  obtain ⟨P,hP,hp⟩ := operator_det (f:=jdet) hh (fun i => related_J (hw i))
  have he : (fun z => (N z).det) =ᶠ[𝓝[≠] α]
      (fun z => ∏ i, (J (cosh z) (w i z)).det) := by
    filter_upwards [hN.unique hP α,hp] with z h1 h2
    rw [h1,h2]
  rw [meromorphicOrderAt_congr he,meromorphicOrderAt_fun_prod (fun i _ => (related_J (hw i)).1)]
  simp_rw [hj]
  exact (map_sum (WithTop.addHom : ℤ →+ WithTop ℤ) j univ).symm

theorem at_angle (hN : RealAction jdet N)
    (h : Responses n m d) (hm : 2 ≤ m) (hd : d.Coprime m) :
    meromorphicOrderAt (fun z => (N z).det) (Step60.Fusion.angle d m) =
      ((orderSum n m):WithTop ℤ) := by
  obtain ⟨U,H,A,T,τ,R,P,L,hg,hq,ht,hv,hc⟩ := h.interior hm hd
  obtain ⟨w,b,j,hw⟩ := at_node hg hm hd
  have he : (∑ i, j i) = -((m:ℤ)-2)*Step64.Angles.U n m := by
    rw [←hc,mul_sum]
    exact sum_congr rfl fun i _ => (hw.branch_order hg hm hd i (hq i) (ht i) (hv i)).1
  have hx : -((m:ℤ)-2)*Step64.Angles.U n m = orderSum n m := by
    linarith [Step64.Angles.pole_count n m]
  rw [frame_order hN hg.frame.unit hw.coordinates hw.jacobian,he,hx]

theorem positive (hN : RealAction jdet N) (h : AtPositive n) :
    meromorphicOrderAt (fun z => (N z).det) 0 = ((2*endpointPower n:ℤ):WithTop ℤ) := by
  obtain ⟨k,H,w,u,p,V,R,hh,hw,hb,hj,hc⟩ := h
  rw [frame_order hN hh hw hj,←levels (fun i => (hb i).range) hc,mul_sum]
  simp [Nat.cast_mul]

end XXZ.Step65.Ray
end

/-! At a rational cosine account for both lifts to the q variable,
including the lift with numerator 2m-d. -/
noncomputable section
open Polynomial Complex Matrix Filter Finset
open scoped Topology
namespace XXZ.Step65.Ray
open Step33 Step37 Step37.FcWronskian Step61.Site Step61.Fixed.Comparison
variable {n : ℕ}
open Step60.Fusion Step61.Orbit Step61.Specialize Step70.Poles PhaseThreeCount Det
variable {m d : ℕ}
variable {α ζ : ℂ} {N : ℂ → FcMat n}

theorem periodic_order {f : ℂ → ℂ} (h : frac f) (hm : Meromorphic f)
    (hz : ∀ z, meromorphicOrderAt f z ≠ ⊤)
    (he : exp (-α) = exp (-ζ)) : meromorphicOrderAt f α = meromorphicOrderAt f ζ := by
  obtain ⟨a,b,_,_,ho,_⟩ := continuation h hm hz
  have hh := ho α
  rw [he,←ho ζ] at hh
  exact WithTop.add_right_cancel WithTop.coe_ne_top hh

theorem finite_J (h : RealAction jdet N) (z : ℂ) :
    meromorphicOrderAt (fun w => (N w).det) z ≠ ⊤ := by
  apply order_finite_of_ray (meromorphic_det h.1)
  intro t ht
  obtain ⟨M,_,hm,-⟩ := (Pivots.positive_re n (α:=(t:ℂ)) ht).operators
  exact right_ne_zero_of_mul ((determinant_real hm.1 h ht) ▸
    mul_ne_zero (nonvanishing n ht) (B_real_nonzero hm.1 ht) :
      factor n t * (N t).det ≠ 0)

theorem lifts (hx : 2*cosh α = 2*cosh ζ) :
    exp (-α) = exp (-ζ) ∨ exp (-α) = exp ζ := by
  rw [two_cosh,two_cosh] at hx
  have hh : (exp (-α)-exp (-ζ))*(exp (-α)-exp ζ) = 0 := by
    have h1 : exp α*exp (-α) = 1 := by rw [←exp_add,add_neg_cancel,exp_zero]
    have h2 : exp ζ*exp (-ζ) = 1 := by rw [←exp_add,add_neg_cancel,exp_zero]
    linear_combination (exp (-α))*hx - h1 + h2
  simpa [sub_eq_zero] using hh

theorem conjugate_angle (hd : d ∈ Angle.numerators m) :
    (2*m-d).Coprime m ∧ exp (-(Step60.Fusion.angle (2*m-d) m)) = exp (Step60.Fusion.angle d m) := by
  obtain ⟨h1,h2⟩ := mem_filter.mp hd
  have hx := mem_range.mp h1
  have hp : m.Coprime d := h2
  constructor
  · have hu : 2*m-d = (m-d)+m := by omega
    rw [hu,Nat.coprime_add_self_left]
    exact ((Nat.coprime_self_sub_right hx.le).mpr hp).symm
  have hm : (m:ℂ) ≠ 0 := by exact_mod_cast (show m≠0 by omega)
  rw [show -Step60.Fusion.angle (2*m-d) m = Step60.Fusion.angle d m - (2*Real.pi*I) by
    unfold Step60.Fusion.angle
    rw [Nat.cast_sub (by omega)]
    push_cast
    field_simp
    <;> ring,exp_periodic.sub_eq]

set_option maxHeartbeats 1000000 in
theorem lift_order (h : RealAction jdet N) (hf : ∀ i j, frac (fun z => N z i j))
    (ha : ∀ m d : ℕ, 2 ≤ m → d.Coprime m → Responses n m d)
    (hm : 2 ≤ m) (hd : d ∈ Angle.numerators m)
    (he : 2*cosh α = (Angle.node m d:ℂ)) :
    meromorphicOrderAt (fun w => (N w).det) α = (orderSum n m : WithTop ℤ) := by
  rw [node_eq] at he
  have hp {ζ : ℂ} := periodic_order (α:=α) (ζ:=ζ) (frac.det hf) (meromorphic_det h.1) (finite_J h)
  rcases lifts he with hl|hl
  · have hc := (Angle.valid hm hd).2.2.symm
    exact (hp hl).trans (at_angle h (ha m d hm hc) hm hc)
  obtain ⟨hc,hx⟩ := conjugate_angle hd
  exact (hp (hl.trans hx.symm)).trans (at_angle h (ha m _ hm hc) hm hc)

end XXZ.Step65.Ray
end
