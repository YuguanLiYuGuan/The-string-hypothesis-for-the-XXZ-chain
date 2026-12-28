import XXZ.PhaseThreeChartGauge
import XXZ.PhaseThreeNearbySource

/-! From arbitrary limits of off-angle solutions to honest centre fibres.
The omitted coefficient is restored in the original Q, τ coordinates.
The uniqueness check is on these polynomial pairs, not on their roots. -/
noncomputable section
open Polynomial Complex
namespace XXZ.Step61.Chart
open Step37 FcWronskian Step60.Fusion Orbit Auxiliary
variable {n m d k r D : ℕ} {a : ℂ} {R B V Q T : ℂ[X]}

def centerV (D m d : ℕ) (R : ℂ[X]) (x : Values k r) :=
  restore D d R (orbitLambda m d) (first x) (second ordinary x)

theorem member (hr : r ≤ k) (x : Values k r) (h : centerPolynomial x = V) :
    ∀ i, MvPolynomial.eval x (atCenter k r i) =
      Limit.segment k k r (Dimension.low k V) i := by
  intro i
  rw [←h,atCenter,←centerPolynomial_low]
  have hi : eqIndex i < 2*k := (finSumFinEquiv i).isLt.trans_le (by omega)
  simp [Limit.segment,hi,Dimension.low]

theorem invert_center (hm : 2 ≤ m) (hd : d.Coprime m) (he : D+r*m=n)
    (h : AtAngle D m d r a Q T V) :
    ∃ k : ℕ, r ≤ k ∧ k*m ≤ n ∧
    ∃ R f : ℂ[X], R.Monic ∧ R.natDegree=n-k*m ∧ NoOrbit (orbitLambda m d) R ∧
      f.Monic ∧ f.natDegree=2*k ∧ TraceAt m d Q R f ∧
      ∃ x : localFibre k r (Limit.segment k k r (Dimension.low k f)),
        Auxiliary.scalar x.val = a ∧ R*(first x.val).comp (orbitLambda m d) = T ∧
          R*(centerV D m d R x.val).comp (orbitLambda m d) = V := by
  obtain ⟨R,B,S,hr,hb,hno,hQ,hT,hD,hv,hc,ht,hf,hdeg,hP⟩ :=
    h.factorization (by omega) hd
  let p := B.natDegree
  let k := p+r
  have ht' : R.natDegree+k*m=n := by unfold k p;rw [add_mul,←add_assoc,←hD,he]
  refine ⟨k,by unfold k;omega,by omega,R,_,hr,by omega,hno,hf,hdeg,ht,?_⟩
  have hp : B.natDegree = k-r := by unfold k p;omega
  have he' : k+r=B.natDegree+2*r := by unfold k p;omega
  let S₀ := canonical d (k-r) B S
  let w : Values k r := coord (k-r) (k+r) a B S₀
  have hf' : centerPolynomial w = rhs d a B S := by
    dsimp [w,S₀]
    rw [←hp,he',←hP]
  refine ⟨⟨w,by unfold k;omega,member (by unfold k;omega) w hf'⟩,?_,?_,?_⟩
  · exact coord_scalar (by unfold k;omega) _ _ fun h0 => h.scalar (by unfold k at h0;omega)
  · change R*(first w).comp _ = T
    rw [show first w = B from coord_first hb hp _ _ _,hQ]
  · change R*(centerV D m d R w).comp _ = V
    have h₁ : second ordinary w = S₀ :=
      coord_second (by unfold k;omega) B a (canonical_bound (by unfold k;omega)
        hp (he'.symm ▸ hv)) (canonical_zero hb hp _ _) (fun hi =>
          canonical_lead hi hp (by
            rw [←hp,he',Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,add_sub_cancel_left]
            exact hc (by unfold k at hi;omega)))
    have h₂ : (R*B.comp (orbitLambda m d)).coeff D = 1 := by
      rw [←hQ,←h.degree,coeff_natDegree,h.monic.leadingCoeff]
    have h₃ : (R*S.comp (orbitLambda m d)).coeff D = 0 := hT ▸ h.repr
    rw [centerV,h₁,show first w = B from coord_first hb hp _ _ _,
      show S₀ = canonical d (k-r) B S from rfl,restore_canonical h₂ h₃,hT]

theorem distinct (hm : 0 < m)
    {R' : ℂ[X]} (hR : R.Monic) (hR' : R'.Monic) (hr : NoOrbit (orbitLambda m d) R)
    (hr' : NoOrbit (orbitLambda m d) R') {x y : Values k r}
    (ha : Auxiliary.scalar x = Auxiliary.scalar y)
    (hq : R*(first x).comp (orbitLambda m d) = R'*(first y).comp (orbitLambda m d))
    (ht : R*(centerV D m d R x).comp (orbitLambda m d) =
      R'*(centerV D m d R' y).comp (orbitLambda m d)) : R = R' ∧ x = y := by
  have hz : 0 < (orbitLambda m d).natDegree := by rw [(lambda_lead hm d).2];exact hm
  obtain ⟨he,hb⟩ := NoOrbit.unique hz hr hr' hR hR'
    (Nearby.first_monic x).1.ne_zero (Nearby.first_monic y).1.ne_zero hq
  subst R'
  have hv := comp_inj hz (mul_left_cancel₀ hR.ne_zero ht)
  refine ⟨rfl,?_⟩
  calc
    x = coord (k-r) (k+r) (Auxiliary.scalar x) (first x) (canonical d (k-r) (first x)
        (centerV D m d R x)) := (restore_coords _ _ _ _ _).symm
    _ = y := by rw [ha,hb,hv]; exact restore_coords _ _ _ _ _

end XXZ.Step61.Chart

