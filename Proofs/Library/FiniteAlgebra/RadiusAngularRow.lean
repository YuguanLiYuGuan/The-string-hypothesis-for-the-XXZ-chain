import XXZ.PhaseThreeRadiusPhase
/-! Finite and analytic factors in the angular coordinate. From
    ../lean/XXZ/FusionPhysicalAngularInverse.lean through Angular and
    StepElevenRow.lean, lines 89–241, in the 4.19 development. -/
noncomputable section
open Polynomial Complex Metric
namespace XXZ.FusionPhysicalAngularInverse
open FusionPhysicalShallowShift FusionPhysicalAnnulus FusionPhysicalRowComparison
open FusionAngularInverse FusionWidePhysical FusionWideEndpoint PhysicalFusionAngularPhase
open FusionPhysicalFirstUniform (markAt)
open FusionPhysicalSmallerEndpoint (d nums dens)
open FusionPhysicalPriorRow (Prior)
open FusionPhysicalRowInduction (Source Active)
open FusionPhysicalInteriorBound (PhysicalRow)
open FusionPhysicalSmallerEndpoint (previous_count)
open FusionPhysicalRowComparison (slopes)
open PhysicalFusionAngularPhase (signed)

def tail (q : ℂ) (r : ℕ) (xs : Layers) :=
  (markAt q (r:ℤ) xs).deep++(markAt q ((r:ℤ)+2) xs).deep
def middleRoots (q : ℂ) (r : ℕ) (xs : Layers) :=
  (markAt q (r:ℤ) xs).middle++(markAt q ((r:ℤ)+2) xs).middle

/-- Both the finite products and the analytic factor use the same complete
zero polynomial J of the preceding physical fusion row. -/
def logarithm (L r : ℕ) (q : ℂ) (xs : Layers) (J : ℂ[X]) (y : ℂ) :=
  rowLog (d q r xs) (coefficients q (nums J) (dens q r xs) (tail q r xs)) y +
    log (Xi L q (q*y) r xs J)/(d q r xs:ℂ)

theorem finite_data {L r : ℕ} {A J : ℂ[X]} {q : ℂ} {xs : Layers} {R : ℝ} {E : ℂ→ℂ}
    (prior : Prior L r q A xs (1/R) J E) (nq : q≠0) (uq:‖q‖≤1)
    (shell:∀a∈xs,1/2≤‖a.2‖ ∧ ‖a.2‖≤2) (big : 8≤R) (active : 1≤d q r xs) :
    Previous R (d q r xs) (nums J) (dens q r xs) 1 1 := by
  have rp : 0<R := by linarith
  refine ⟨previous_count r xs prior.degree active,?_,?_,by norm_num,by norm_num⟩
  · intro z hz
    obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hz
    have b : 2/R<‖a‖:=by simpa only [mul_one_div] using (prior.location a (Multiset.mem_toList.mp ha)).1
    have ap := (div_pos (by norm_num : (0:ℝ)<2) rp).trans b
    rw [div_lt_iff₀ rp] at b
    rw [norm_inv,←one_div,div_le_iff₀ ap]
    linarith
  · intro z hz
    change z∈(_++_++_) at hz
    rcases List.mem_append.mp hz with prev|mid
    · rcases List.mem_append.mp prev with par|h
      · by_cases ev:Even r
        · have ez:z= -1 := by simpa [ev] using par
          rw [ez];norm_num;linarith
        · simp [ev] at par
      · exact ((slopes nq uq shell r).1 _ h).trans (by linarith)
    · obtain ⟨a,ha,rfl⟩:=List.mem_map.mp mid
      have loc:=FusionPhysicalFirstUniform.middle_bound (q:=q) shell (edge r) a ha
      have ap : 0<‖a‖ := by linarith [loc.1]
      rw [norm_inv,←one_div,div_le_iff₀ ap]
      nlinarith [mul_le_mul big loc.1 (by norm_num) (by linarith : 0≤R)]

theorem with_unit {k:ℕ} (hd:0<k) (q y:ℂ) (g T:ℂ→ℂ)
    (nz:T (q*y)≠0) (ni:T (q*y⁻¹)≠0) :
    (phase (fun z => g z+log (T (q*z))/(k:ℂ)) y)^k =
    (phase g y)^k*(T (q*y⁻¹)/T (q*y)) := by
  have nd:(k:ℂ)≠0 := by exact_mod_cast hd.ne'
  simp only [phase,mul_pow,←Complex.exp_nat_mul]
  rw [show (k:ℂ)*(g y⁻¹+log (T (q*y⁻¹))/k-(g y+log (T (q*y))/k))=
    (k:ℂ)*(g y⁻¹-g y)+(log (T (q*y⁻¹))-log (T (q*y))) by field_simp [nd];ring,
    exp_add,exp_sub,exp_log ni,exp_log nz]
  ring

def Angular (L r : ℕ) (q : ℂ) (A : ℂ[X]) (xs : Layers) (J : ℂ[X]) : Prop :=
  let l:=logarithm L r q xs J
  SmallLog l ∧
    (∀y:ℂ, Shell y → V L q A (-((r:ℤ)+1)) y/V L q A ((r:ℤ)+1) y =
      -(phase l y)^(d q r xs)*((middleRoots q r xs).map (shellFactor y)).prod) ∧
    ∀v:ℂ, 3/4≤‖v‖ → ‖v‖≤5/4 → ∃!y:ℂ, Shell y ∧ phase l y=v
theorem of_rowEleven {L r : ℕ} {A P : ℂ[X]} {q : ℂ} {xs : Layers} {R : ℝ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (active:1≤d q r xs) (row:PhysicalRow L r q A P xs (1/R) (1/16)) :
    ∃J:ℂ[X], ∃E:ℂ→ℂ, Prior L r q A xs (1/R) J E ∧ Angular L r q A xs J := by
  have rp:0<R := by linarith
  have posq:=norm_nonneg q
  have w:=mul_nonneg (mul_nonneg posq rp.le) (show 0≤R-256 by linarith)
  have w':=mul_nonneg posq (show 0≤R-1 by linarith)
  have near : 16384*((3*R+1)*‖q‖)≤1 := by nlinarith only [w,w',thin]
  have qr : ‖q‖*R≤1/49152 := by nlinarith only [near,posq]
  have uq : ‖q‖≤1/8 := by nlinarith only [qr,w']
  have sh : 2*‖q‖≤1/R := by rw [le_div_iff₀ rp];linarith
  have gap : 2*‖q‖<1/R := by rw [lt_div_iff₀ rp];linarith
  have sm : 1/R<1/4 := by rw [div_lt_iff₀ rp];linarith
  obtain ⟨J,E,prior⟩:=FusionPhysicalPriorRow.from_row src.monic src.degree src.reciprocal nq (by linarith)
    src.wronskian src.marks src.shell gap sm row
  let m:=markAt q (r:ℤ) xs
  let n:=markAt q ((r:ℤ)+2) xs
  let g:=rowLog (d q r xs) (coefficients q (nums J) (dens q r xs) (tail q r xs))
  let T:=fun z:ℂ=>Xi L q z r xs J
  have prev:=finite_data prior nq (by linarith) src.shell (by linarith) active
  have deeper:∀a∈tail q r xs, ‖a‖≤2*‖q‖ := by
    intro a ha
    exact (List.mem_append.mp ha).elim (FusionPhysicalFirstUniform.deep_bound nq (by linarith) src.shell _ a)
      (FusionPhysicalFirstUniform.deep_bound nq (by linarith) src.shell _ a)
  have finite:=FusionCompressedAngularPhase.compressed_log m n active rfl q (nums J) (dens q r xs)
    (by linarith) prev deeper near
  have step (z:ℂ) (hz:‖z‖≤2) : ‖q*z‖≤2*(1/R) := by
    rw [norm_mul];linarith [mul_le_mul_of_nonneg_left hz posq,one_div_pos.mpr rp]
  have ni (z:ℂ) (hz:‖z‖≤2) : T (q*z)≠0 := by
    have e := (prior.inner _ (step z hz)).1
    intro bad
    change Xi L q (q*z) r xs J=0 at bad
    rw [bad,zero_sub,norm_neg,norm_one] at e
    norm_num at e
  have data : SmallLog (logarithm L r q xs J) := by
    change SmallLog (fun y:ℂ => g y+log (T (q*y))/(d q r xs:ℂ))
    apply FusionPhysicalAngularStep.small_log (T:=T) (g:=g) (d:=d q r xs) (q:=q) (s:=1/R) (ε:=1/16) active finite
    · intro z hz w hw
      have c (u:ℂ) (hu:u∈closedBall 0 (2*(1/R))) := (prior.inner u (by simpa [mem_closedBall] using hu)).1
      dsimp only [T]
      simp_rw [FusionPhysicalInnerComparison.xi_eq L r q _ xs J prior.origin] at c ⊢
      apply FusionInnerLogarithm.row_log row prior.monic (fun y h=>(prior.location y h).1) sh _ hz hw
      exact fun u hu => (c u hu).trans_eq (by norm_num)
    · have dp : (1:ℝ)≤d q r xs := by exact_mod_cast active
      rw [div_div_eq_mul_div,div_one]
      nlinarith
  refine ⟨J,E,prior,data,?_,inverse_exists data⟩
  intro y hy
  have yi : ‖y⁻¹‖≤2 := by
    rw [norm_inv,←one_div,div_le_iff₀ (by linarith [hy.1] : 0<‖y‖)];linarith [hy.1]
  have smc : ∀a∈coefficients q (nums J) (dens q r xs) (tail q r xs), ‖a.2‖≤1/4 := by
    intro a ha
    simp only [coefficients,signed,List.mem_append,List.mem_map] at ha
    rcases ha with ⟨b,hb,rfl⟩|⟨b,hb,rfl⟩
    · rcases hb with ⟨c,hc,rfl⟩|h
      · rw [norm_mul]; nlinarith [mul_le_mul_of_nonneg_left (prev.2.1 _ hc) posq]
      · exact (deeper _ h).trans (by linarith)
    · obtain ⟨c,hc,rfl⟩:=hb
      rw [norm_mul];nlinarith [mul_le_mul_of_nonneg_left (prev.2.2.1 _ hc) posq]
  have base:=phase_power active q y hy (nums J) (dens q r xs) (tail q r xs) smc
  have prod:=with_unit active q y g T (ni _ hy.2) (ni _ yi)
  change (phase (logarithm L r q xs J) y)^(d q r xs)=_*_ at prod
  rw [FusionPhysicalSmallerEndpoint.raw_endpoint L A src.monic src.origin nq (norm_pos_iff.mp (by linarith [hy.1]))
    src.reciprocal r src.marks,FusionPhysicalSmallerEndpoint.compressed_G prior nq (by linarith) src.shell
    (by linarith) (step _ hy.2) (step _ yi),prod]
  dsimp only [g,T] at *
  rw [base]
  unfold middleRoots tail
  ring
/-- Every occupied depth of the same marked physical solution admits the
actual logarithm and its unique inverse on the entire middle annulus. -/
theorem allEleven {L D:ℕ} {q:ℂ} {A P:ℂ[X]} {xs:Layers} {R:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (last:Active xs D) :
    ∀ r, r+1≤D → ∃J:ℂ[X], ∃E:ℂ→ℂ, Prior L r q A xs (1/R) J E ∧ Angular L r q A xs J := by
  intro r hr
  have act : 1≤d q r xs := by
    apply FusionPhysicalSmallerEndpoint.d_positive
    obtain ⟨a,ha,b⟩:=last
    exact ⟨a,ha,by omega⟩
  exact XXZ.FusionPhysicalAngularInverse.of_rowEleven src nq large thin act (XXZ.FusionPhysicalAllRows.allEleven src nq large thin last r (by omega))
end XXZ.FusionPhysicalAngularInverse
end
noncomputable section
open Polynomial Complex
namespace XXZ.FusionPhysicalWidePhase
open FusionPhysicalAngularInverse (Angular logarithm tail middleRoots)
open FusionPhysicalShallowShift FusionPhysicalRowInduction FusionPhysicalAnnulus
open FusionPhysicalPriorRow (Prior)
open FusionPhysicalSmallerEndpoint (d nums dens)
open FusionWidePhysical FusionWideEndpoint PhysicalFusionAngularPhase FusionAngularInverse
open FusionPhysicalAngularInverse (finite_data with_unit)
open PhysicalFusionAngularPhase (signed)
theorem coefficient_boundEleven {L r:ℕ} {q:ℂ} {A P J:ℂ[X]} {E:ℂ→ℂ} {xs:Layers} {R:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (qs:‖q‖≤1) (large:R=256)
    (prior:Prior L r q A xs (1/R) J E) (act:0<d q r xs)
    (a:ℂ) (ha:a∈(coefficients q (nums J) (dens q r xs) (tail q r xs)).map Prod.snd) :
      ‖a‖≤‖q‖*(R/2) := by
    have prev:=finite_data prior nq qs src.shell (by linarith) act
    obtain ⟨v,hv,rfl⟩:=List.mem_map.mp ha
    simp only [coefficients,signed,List.mem_append,List.mem_map] at hv
    rcases hv with ⟨z,hz,rfl⟩|⟨z,hz,rfl⟩
    · rcases hz with ⟨c,hc,rfl⟩|ht
      · rw [norm_mul];gcongr;exact prev.2.1 _ hc
      · have b:‖z‖≤2*‖q‖ := (List.mem_append.mp ht).elim
          (FusionPhysicalFirstUniform.deep_bound nq qs src.shell _ z)
          (FusionPhysicalFirstUniform.deep_bound nq qs src.shell _ z)
        nlinarith [mul_nonneg (norm_nonneg q) (show 0≤R-4 by linarith)]
    · obtain ⟨c,hc,rfl⟩:=hz
      rw [norm_mul];gcongr;exact prev.2.2.1 _ hc
/-- All finite factors and the shifted physical unit stay nonzero throughout
the annulus containing all the roots of the preceding row. -/
theorem identityEleven {L r:ℕ} {q:ℂ} {A P J:ℂ[X]} {E:ℂ→ℂ} {xs:Layers} {R:ℝ}
    (src:Source L q A P xs) (nq:q≠0) (large:R=256) (thin:‖q‖*R^2≤1/65536)
    (prior:Prior L r q A xs (1/R) J E) (act:0<d q r xs) {y:ℂ}
    (ny:y≠0) (uy:‖y‖≤R/2) (iy:‖y⁻¹‖≤R/2) :
    V L q A (-((r:ℤ)+1)) y/V L q A ((r:ℤ)+1) y =
      -(phase (logarithm L r q xs J) y)^(d q r xs)*((middleRoots q r xs).map (shellFactor y)).prod := by
  have rp:0<R:=by linarith
  have qs:‖q‖≤1:=by
    have g:1<R^2:=by nlinarith [sq_nonneg (R-1)]
    nlinarith [mul_nonneg (norm_nonneg q) (sub_nonneg.mpr g.le)]
  have prev:=finite_data prior nq qs src.shell (by linarith) act
  let g:=rowLog (d q r xs) (coefficients q (nums J) (dens q r xs) (tail q r xs))
  let T:=fun z:ℂ=>Xi L q z r xs J
  have ok (a:ℂ × ℂ) (ha:a∈coefficients q (nums J) (dens q r xs) (tail q r xs)) (z:ℂ)
      (hz:‖z‖≤R/2) : 1-a.2*z≠0 := by
    have h:=mul_le_mul (XXZ.FusionPhysicalWidePhase.coefficient_boundEleven src nq qs large prior act _ (List.mem_map.mpr ⟨a,ha,rfl⟩)) hz (norm_nonneg _) (by positivity)
    intro bad
    rw [←norm_mul,(sub_eq_zero.mp bad).symm,norm_one] at h
    nlinarith
  have step (z:ℂ) (h:‖z‖≤R/2) : ‖q*z‖≤2*(1/R) := by
    rw [norm_mul,mul_one_div,le_div_iff₀ rp]
    have scale:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (norm_nonneg q)) rp.le
    nlinarith
  have nt (z:ℂ) (h:‖z‖≤R/2) : T (q*z)≠0 := by
    have small:=(prior.inner _ (step z h)).1
    intro bad
    change Xi L q (q*z) r xs J=0 at bad
    rw [bad,zero_sub,norm_neg,norm_one] at small
    norm_num at small
  have base:=phase_power_of_nonzero act q y (nums J) (dens q r xs) (tail q r xs)
    (fun a ha=>⟨ok a ha _ iy,ok a ha _ uy⟩)
  have unit:=with_unit act q y g T (nt _ uy) (nt _ iy)
  change (phase (logarithm L r q xs J) y)^(d q r xs)=_*_ at unit
  rw [FusionPhysicalSmallerEndpoint.raw_endpoint L A src.monic src.origin nq ny src.reciprocal r src.marks,
    FusionPhysicalSmallerEndpoint.compressed_G prior nq qs src.shell (by linarith) (step _ uy) (step _ iy),unit]
  dsimp only [g,T] at *
  rw [base]
  unfold middleRoots tail
  ring
end XXZ.FusionPhysicalWidePhase
