import XXZ.PhaseThreeRadiusAllRows
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Complex.Liouville
/-! Port of the angular coordinate from ../lean/XXZ/ (4.19).
    FusionAngularInverse, PhysicalFusionAngularPhase through physical_ratio,
    FusionInnerLogarithm, FusionCompressedAngularPhase and
    FusionPhysicalAngularStep through small_log. -/
noncomputable section
open Complex Metric Set
open scoped NNReal
namespace XXZ.FusionAngularInverse

def Shell (z : ℂ) := 1/2≤‖z‖ ∧ ‖z‖≤2
def phase (L : ℂ→ℂ) (z : ℂ) := z*exp (L z⁻¹-L z)
def SmallLog (L : ℂ→ℂ) : Prop := ∀ z : ℂ, ‖z‖≤2 → ∀ w : ℂ, ‖w‖≤2 →
  ‖L z-L w‖≤(1/4096:ℝ)*‖z-w‖

theorem inv_bound {z : ℂ} (hz : Shell z) : ‖z⁻¹‖≤2 := by
  rw [norm_inv,←one_div]
  exact (div_le_iff₀ (by linarith [hz.1] : 0<‖z‖)).mpr (by linarith [hz.1])

private theorem lg {L : ℂ→ℂ} (h : SmallLog L) {z : ℂ} (hz : Shell z) :
    ‖L z⁻¹-L z‖≤1/1024 := by
  have e := h _ (inv_bound hz) _ hz.2
  linarith [norm_sub_le z⁻¹ z,inv_bound hz,hz.2]

theorem displacement {L : ℂ→ℂ} (h : SmallLog L) {z : ℂ} (hz : Shell z) :
    ‖phase L z-z‖≤1/256 := by
  rw [phase,show z*cexp (L z⁻¹-L z)-z=z*(cexp (L z⁻¹-L z)-1) by ring,norm_mul]
  have e := norm_exp_sub_one_le (x:=L z⁻¹-L z) ((lg h hz).trans (by norm_num))
  exact (mul_le_mul hz.2 e (norm_nonneg _) (by norm_num)).trans (by linarith [lg h hz])

/-- The use of the convex disk for the logarithm, before composing with
inversion, controls chords even across the hole of the annulus. -/
theorem chord {L : ℂ→ℂ} (h : SmallLog L) {z w : ℂ} (hz : Shell z) (hw : Shell w) :
    ‖(phase L z-z)-(phase L w-w)‖≤(1/64:ℝ)*‖z-w‖ := by
  let a := L z⁻¹-L z
  let b := L w⁻¹-L w
  have az : ‖a‖≤1/1024 := lg h hz
  have bw : ‖b‖≤1/1024 := lg h hw
  have invdiff : ‖z⁻¹-w⁻¹‖≤4*‖z-w‖ := by
    have nz : z≠0 := norm_pos_iff.mp (by linarith [hz.1])
    have nw : w≠0 := norm_pos_iff.mp (by linarith [hw.1])
    rw [inv_sub_inv nz nw,norm_div,norm_mul,norm_sub_rev]
    apply (div_le_iff₀ (mul_pos (norm_pos_iff.mpr nz) (norm_pos_iff.mpr nw))).mpr
    have prod := mul_le_mul hz.1 hw.1 (by norm_num) (norm_nonneg _)
    nlinarith [mul_nonneg (norm_nonneg (z-w)) (sub_nonneg.mpr prod)]
  have delta : ‖a-b‖≤(5/4096:ℝ)*‖z-w‖ := by
    rw [show a-b=(L z⁻¹-L w⁻¹)-(L z-L w) by dsimp [a,b];ring]
    linarith [norm_sub_le (L z⁻¹-L w⁻¹) (L z-L w),h _ (inv_bound hz) _ (inv_bound hw),h _ hz.2 _ hw.2]
  have ab := norm_sub_le a b
  have eb := norm_exp_sub_one_le (x:=b) (bw.trans (by norm_num))
  have boundexp : ‖cexp b‖≤2 := by
    have e := norm_sub_norm_le (cexp b) 1
    simp only [norm_one] at e
    linarith
  have ed : ‖cexp a-cexp b‖≤4*‖a-b‖ := by
    have id : cexp a-cexp b=cexp b*(cexp (a-b)-1) := by rw [mul_sub,←exp_add];simp
    rw [id,norm_mul]
    have sd := norm_exp_sub_one_le (x:=a-b) (by linarith)
    exact (mul_le_mul boundexp sd (norm_nonneg _) (by norm_num)).trans (by ring_nf;norm_num)
  have eq : (phase L z-z)-(phase L w-w)=(z-w)*(cexp b-1)+z*(cexp a-cexp b) := by dsimp [phase,a,b];ring
  rw [eq]
  apply (norm_add_le _ _).trans
  simp only [norm_mul]
  have one : ‖cexp b-1‖≤1/512 := by linarith
  have x := mul_le_mul_of_nonneg_left one (norm_nonneg (z-w))
  have y := mul_le_mul hz.2 ed (norm_nonneg _) (by norm_num)
  linarith [norm_nonneg (z-w)]

theorem inverse_dist {L : ℂ→ℂ} (h : SmallLog L) {z w : ℂ} (hz : Shell z) (hw : Shell w) :
    ‖z-w‖≤(64/63:ℝ)*‖phase L z-phase L w‖ := by
  have e := chord h hz hw
  have tri := norm_sub_le (phase L z-phase L w) ((phase L z-z)-(phase L w-w))
  rw [show (phase L z-phase L w)-((phase L z-z)-(phase L w-w))=z-w by ring] at tri
  linarith

/-- Every target close to the unit circle has exactly one preimage in the
whole annulus. The argument applies to complex, nonradial perturbations. -/
theorem inverse_exists {L : ℂ→ℂ} (h : SmallLog L) (u : ℂ) (lo : 3/4≤‖u‖) (hi : ‖u‖≤5/4) :
    ∃! z : ℂ, Shell z ∧ phase L z=u := by
  let S := closedBall u (1/8:ℝ)
  let T := fun z => u-(phase L z-z)
  have inside {z : ℂ} (hz : z ∈ S) : Shell z := by
    change dist z u ≤ 1/8 at hz
    rw [dist_eq_norm] at hz
    constructor <;> linarith [norm_sub_norm_le z u,norm_sub_norm_le u z,norm_sub_rev z u]
  have maps : MapsTo T S S := by
    intro z hz
    change dist (u-(phase L z-z)) u≤1/8
    rw [dist_eq_norm,sub_sub_cancel_left,norm_neg]
    exact (displacement h (inside hz)).trans (by norm_num)
  let K : ℝ≥0 := 1/64
  have lip : LipschitzOnWith K T S := by
    apply LipschitzOnWith.of_dist_le_mul
    intro z hz w hw
    change dist (u-(phase L z-z)) (u-(phase L w-w)) ≤ _ * dist z w
    rw [dist_sub_left,dist_eq_norm,dist_eq_norm]
    exact chord h (inside hz) (inside hw)
  have contraction : ContractingWith K (maps.restrict T S S) :=
    ⟨by exact_mod_cast (by norm_num : (1/64:ℝ)<1),fun z w => lip z.property w.property⟩
  obtain ⟨z,hz,fix,_⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete maps contraction
    (mem_closedBall_self (by norm_num : (0:ℝ)≤1/8)) (edist_ne_top _ _)
  have result : phase L z=u := by
    change u-(phase L z-z)=z at fix
    linear_combination -fix
  refine ⟨z,⟨inside hz,result⟩,?_⟩
  intro w hw
  have d := inverse_dist h hw.1 (inside hz)
  rw [hw.2,result,sub_self,norm_zero,mul_zero] at d
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm d (norm_nonneg _)))

/-- Pinning the endpoint turns the inverse bound into a relative estimate
without a factor proportional to the number of angular positions. -/
theorem endpoint_relative {L : ℂ→ℂ} (h : SmallLog L) {z : ℂ} (hz : Shell z) (ne : phase L z≠ -1) :
    ‖(1+z)/(1+phase L z)-1‖≤1/63 := by
  have neg : Shell (-1) := by norm_num [Shell]
  have fixed : phase L (-1)= -1 := by simp [phase]
  have nz : 1+phase L z≠0 := by intro eq;apply ne;linear_combination eq
  have e := chord h hz neg
  rw [fixed] at e
  have f := inverse_dist h hz neg
  rw [fixed] at f
  rw [show (1+z)/(1+phase L z)-1=(z-phase L z)/(1+phase L z) by field_simp [nz]; ring,
    norm_div,div_le_iff₀ (norm_pos_iff.mpr nz),norm_sub_rev z]
  simp only [sub_self,sub_zero,sub_neg_eq_add] at e f
  rw [add_comm (1:ℂ)]
  linarith

/-- The two lists give zeros and poles in a local factorization of the
annular unit. Their elements are the coefficients in factors of the form
1-aY. Repeated entries include multiplicities. -/
def atoms (cs : List (ℂ × ℂ)) (z : ℂ) : ℂ := (cs.map (fun a => a.1*log (1-a.2*z))).sum
def mass (cs : List (ℂ × ℂ)) : ℝ := (cs.map (fun a => ‖a.1‖*‖a.2‖)).sum
def rowLog (d : ℕ) (cs : List (ℂ × ℂ)) (z : ℂ) := atoms cs z/(d:ℂ)

private theorem one_log {a z w : ℂ} (ha : ‖a‖≤1/4) (hz : ‖z‖≤2) (hw : ‖w‖≤2) :
    ‖log (1-a*z)-log (1-a*w)‖≤2*‖a‖*‖z-w‖ := by
  let S := closedBall (0:ℂ) 2
  have small {y} (hy : y∈S) : ‖a*y‖≤1/2 := by
    have bound : ‖y‖≤2 := by simpa [S,mem_closedBall] using hy
    rw [norm_mul]
    exact (mul_le_mul ha bound (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have sh (y) (hy : y∈S) : 1-a*y ∈ slitPlane := by
    apply Complex.ball_one_subset_slitPlane
    simpa only [mem_ball,dist_eq_norm,sub_sub_cancel_left,norm_neg] using (small hy).trans_lt (by norm_num : (1:ℝ)/2<1)
  have diff (y) (hy : y∈S) : HasDerivWithinAt (fun z => log (1-a*z)) ((-a)/(1-a*y)) S y := by
    have base : HasDerivAt (fun z : ℂ => 1-a*z) (-a) y := by simpa using! ((hasDerivAt_const y (1:ℂ)).sub ((hasDerivAt_id y).const_mul a))
    exact (base.clog (sh y hy)).hasDerivWithinAt
  have bound (y) (hy : y∈S) : ‖(-a)/(1-a*y)‖ ≤ 2*‖a‖ := by
    have lo := norm_sub_norm_le (1:ℂ) (a*y)
    rw [norm_one] at lo
    have good := small hy
    rw [norm_div,norm_neg,div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (norm_nonneg a) (show 0 ≤ ‖1-a*y‖-1/2 by linarith)]
  exact (convex_closedBall (0:ℂ) (2:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le diff bound
    (by simpa [S,mem_closedBall] using hw) (by simpa [S,mem_closedBall] using hz)

theorem rowLog_chord {d : ℕ} (hd : 0<d) (cs : List (ℂ × ℂ))
    (factor : ∀ a∈cs, ‖a.2‖≤1/4) {z w : ℂ} (hz : ‖z‖≤2) (hw : ‖w‖≤2) :
    ‖rowLog d cs z-rowLog d cs w‖≤(2*mass cs/(d:ℝ))*‖z-w‖ := by
  have bound (xs : List (ℂ × ℂ)) (h : ∀ a∈xs, ‖a.2‖≤1/4) :
      ‖atoms xs z-atoms xs w‖≤2*mass xs*‖z-w‖ := by
    induction xs with
    | nil => simp [atoms,mass]
    | cons a xs ih =>
      have e := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
      have term := one_log (h a (by simp)) hz hw
      have id : atoms (a::xs) z-atoms (a::xs) w =
          a.1*(log (1-a.2*z)-log (1-a.2*w))+(atoms xs z-atoms xs w) := by simp [atoms];ring
      rw [id]
      apply (norm_add_le _ _).trans
      rw [norm_mul]
      have m : mass (a::xs)=‖a.1‖*‖a.2‖ + mass xs := by simp [mass]
      rw [m]
      nlinarith [mul_le_mul_of_nonneg_left term (norm_nonneg a.1)]
  rw [rowLog,rowLog,←sub_div,norm_div,Complex.norm_natCast]
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (bound cs factor) (le_of_lt (by exact_mod_cast hd))

theorem smallLog_of_mass {d : ℕ} (hd : 0<d) (cs : List (ℂ × ℂ))
    (factor : ∀ a∈cs, ‖a.2‖≤1/4) (budget : 8192*mass cs ≤ d) : SmallLog (rowLog d cs) := by
  intro z hz w hw
  apply (rowLog_chord hd cs factor hz hw).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [div_le_iff₀ (by exact_mod_cast hd)]
  linarith

end XXZ.FusionAngularInverse
end
noncomputable section
open Complex Polynomial
namespace XXZ.PhysicalFusionAngularPhase
open FusionAngularInverse FusionWidePhysical FusionWideEndpoint

def signed (w : ℂ) (xs : List ℂ) := xs.map (fun z => (w,z))

def coefficients (q : ℂ) (nums dens tail : List ℂ) : List (ℂ × ℂ) :=
  signed 1 (nums.map (q*·) ++ tail) ++ signed (-1) (dens.map (q*·))

private theorem exp_atoms (xs : List ℂ) {z w : ℂ}
    (ok:∀a∈xs,1-a*z≠0 ∧ 1-a*w≠0) :
    exp (atoms (signed 1 xs) z-atoms (signed 1 xs) w)=factors xs z w := by
  induction xs with
  | nil => simp [atoms,signed,factors]
  | cons a xs ih =>
    have nz:=ok a (by simp)
    have id : atoms (signed 1 (a::xs)) z-atoms (signed 1 (a::xs)) w =
        (log (1-a*z)-log (1-a*w)) + (atoms (signed 1 xs) z-atoms (signed 1 xs) w) := by
      simp [atoms,signed]; ring
    rw [id,exp_add,ih (fun b hb => ok b (List.mem_cons_of_mem _ hb)),exp_sub,
      exp_log nz.1,exp_log nz.2]
    simp [factors,mul_comm]

private theorem neg_atoms (xs : List ℂ) (z : ℂ) :
    atoms (signed (-1) xs) z= -atoms (signed 1 xs) z := by
  induction xs with
  | nil => simp [atoms,signed]
  | cons a xs ih =>
    simpa [atoms,signed,add_comm] using congrArg (fun t : ℂ => -log (1-a*z)+t) ih

private theorem scaled_factors (q z w : ℂ) (xs : List ℂ) :
    factors (xs.map (q*·)) z w=factors xs (q*z) (q*w) := by
  induction xs with
  | nil => simp [factors]
  | cons a xs ih =>
    change ((1-z*(q*a))/(1-w*(q*a)))*factors (xs.map (q*·)) z w = ((1-q*z*a)/(1-q*w*a))*factors xs (q*z) (q*w)
    rw [ih,show z*(q*a)=q*z*a by ring,show w*(q*a)=q*w*a by ring]

private theorem norm_inv_of_shell {Y : ℂ} (hy : Shell Y) : ‖Y⁻¹‖≤2 := by
  rw [norm_inv,←one_div]
  exact (div_le_iff₀ (by linarith [hy.1] : 0<‖Y‖)).mpr (by linarith [hy.1])

/-- The exponential variable removes precisely the deep, shallow and bare
linear factors in the exact ratio. Middle roots remain present with their
full multiplicities. -/
theorem phase_power_of_nonzero {d : ℕ} (hd : 0<d) (q Y : ℂ)
    (nums dens tail : List ℂ)
    (small : ∀ a∈coefficients q nums dens tail, 1-a.2*Y⁻¹≠0 ∧ 1-a.2*Y≠0) :
    (phase (rowLog d (coefficients q nums dens tail)) Y)^d =
      Y^d*(factors nums (q*Y⁻¹) (q*Y)*factors dens (q*Y) (q*Y⁻¹))*factors tail Y⁻¹ Y := by
  let ps := nums.map (q*·)++tail
  let ns := dens.map (q*·)
  have sp {a} (ha : a∈ps) : 1-a*Y⁻¹≠0 ∧ 1-a*Y≠0 := small (1,a) (by
    apply List.mem_append_left; exact List.mem_map_of_mem ha)
  have sn {a} (ha : a∈ns) : 1-a*Y⁻¹≠0 ∧ 1-a*Y≠0 := small (-1,a) (by
    apply List.mem_append_right; exact List.mem_map_of_mem ha)
  have logs (z : ℂ) : atoms (coefficients q nums dens tail) z =
      atoms (signed 1 ps) z-atoms (signed 1 ns) z := by
    change atoms (signed 1 ps++signed (-1) ns) z = _
    rw [sub_eq_add_neg,←neg_atoms ns]
    simp [atoms]
  have nd : (d:ℂ)≠0 := by exact_mod_cast (Nat.ne_of_gt hd)
  rw [phase,mul_pow,←exp_nat_mul]
  have expid : (d:ℂ)*(rowLog d (coefficients q nums dens tail) Y⁻¹-
      rowLog d (coefficients q nums dens tail) Y) =
      (atoms (signed 1 ps) Y⁻¹-atoms (signed 1 ps) Y)+
      (atoms (signed 1 ns) Y-atoms (signed 1 ns) Y⁻¹) := by
    simp only [rowLog,logs]; field_simp [nd];ring
  rw [expid,exp_add,exp_atoms ps (fun _ h => sp h),
    exp_atoms ns (fun _ h => (sn h).symm)]
  have ap (a b : List ℂ) (z w : ℂ) : factors (a++b) z w=factors a z w*factors b z w := by
    simp [factors]
  dsimp [ps,ns]
  rw [ap,scaled_factors,scaled_factors];ring

theorem phase_power {d : ℕ} (hd : 0<d) (q Y : ℂ) (hy : Shell Y)
    (nums dens tail : List ℂ)
    (small : ∀ a∈coefficients q nums dens tail, ‖a.2‖≤1/4) :
    (phase (rowLog d (coefficients q nums dens tail)) Y)^d =
      Y^d*(factors nums (q*Y⁻¹) (q*Y)*factors dens (q*Y) (q*Y⁻¹))*factors tail Y⁻¹ Y := by
  apply phase_power_of_nonzero hd
  intro a ha
  have nz (z:ℂ) (hz:‖z‖≤2):1-a.2*z≠0 := by
    intro bad
    have b:=mul_le_mul (small a ha) hz (norm_nonneg _) (by norm_num)
    rw [←norm_mul,(sub_eq_zero.mp bad).symm,norm_one] at b
    norm_num at b
  exact ⟨nz _ (norm_inv_of_shell hy),nz _ hy.2⟩

def rowCoefficients (L : ℕ) (q : ℂ) (j : ℤ) (m n : Mark) :=
  coefficients q (List.replicate (2*L+1) (scaled q j))
    (negative q j (m.shallow++n.shallow)) (m.deep++n.deep)

theorem physical_ratio (L : ℕ) (A : ℂ[X]) (mon : A.Monic) {q Y : ℂ} (nq : q≠0)
    (hy : Shell Y) (recip : ∀ z : ℂ, z≠0 → A.eval z=z^L*A.eval z⁻¹) (j : ℤ)
    (m n : Mark) (lm : m.marks A (q^(j-1))) (ln : n.marks A (q^(j+1)))
    (nm : ∀ z∈m.roots,z≠0) (nn : ∀ z∈n.roots,z≠0) (hd : 0<count m+count n)
    (small : ∀ a∈rowCoefficients L q j m n, ‖a.2‖≤1/4) :
    V L q A (-j) Y / V L q A j Y =
      -(phase (rowLog (count m+count n) (rowCoefficients L q j m n)) Y)^(count m+count n)*
      ((m.middle++n.middle).map (shellFactor Y)).prod := by
  have ny : Y≠0 := norm_pos_iff.mp (by linarith [hy.1])
  rw [direct_endpoint L A mon nq ny recip j m n lm ln nm nn]
  unfold rowCoefficients
  rw [phase_power hd q Y hy _ _ _ small]
  unfold endpoint
  ring
end XXZ.PhysicalFusionAngularPhase
end
noncomputable section
open Polynomial Complex Metric Set
namespace XXZ.FusionInnerLogarithm
open FusionWronskianNormalized (Row)

/-- Cauchy's estimate on a circle centered at qy. The bound uses the error
from the preceding physical row and does not count its polynomial degree. -/
theorem shifted {T : ℂ→ℂ} {s b:ℝ} {q:ℂ} (ps:0<s) (small:2*‖q‖≤ s)
    (bound:b≤1/2) (reg:DiffContOnCl ℂ T (ball 0 (2*s)))
    (close:∀u∈closedBall 0 (2*s), ‖T u-1‖≤b) {z w:ℂ} (hz:‖z‖≤2) (hw:‖w‖≤2) :
    ‖log (T (q*z))-log (T (q*w))‖≤(2*b*‖q‖/s)*‖z-w‖ := by
  let S:=closedBall (0:ℂ) 2
  have center (y:ℂ) (hy:y∈S) : ‖q*y‖≤ s := by
    have le:‖y‖≤2 := by simpa [S,mem_closedBall] using hy
    rw [norm_mul]
    linarith [mul_le_mul_of_nonneg_left le (norm_nonneg q)]
  have dT (y:ℂ) (hy:y∈S) : DifferentiableAt ℂ T (q*y) := by
    apply reg.differentiableAt isOpen_ball
    simpa [mem_ball] using lt_of_le_of_lt (center y hy) (by linarith : s<2*s)
  have val (y:ℂ) (hy:y∈S) : ‖T (q*y)-1‖≤b :=
    close _ (by simpa [mem_closedBall] using (center y hy).trans (by linarith : s≤2*s))
  have derivB (y:ℂ) (hy:y∈S) : ‖deriv T (q*y)‖≤b/s := by
    have inc (u:ℂ) : dist u (q*y)+s≥‖u‖ := by
      have h := dist_triangle u (q*y) 0
      simp only [dist_zero_right] at h
      linarith [center y hy]
    have sub : ball (q*y) s⊆ball (0:ℂ) (2*s) := by
      intro u hu
      have d:=mem_ball.mp hu
      simp only [mem_ball,dist_zero_right]
      linarith [inc u]
    have t:=Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c:=q*y) ps
      ((reg.sub (differentiable_const (1:ℂ)).diffContOnCl).mono sub)
      (C:=b) (fun u hu=>close u (by
        have d:=mem_sphere.mp hu
        simp only [mem_closedBall,dist_zero_right]
        linarith [inc u]))
    change ‖deriv (fun u:ℂ=>T u-1) (q*y)‖≤b/s at t
    rwa [((dT y hy).hasDerivAt.sub_const (1:ℂ)).deriv] at t
  have slit (y:ℂ) (hy:y∈S) : T (q*y)∈slitPlane := by
    apply Complex.ball_one_subset_slitPlane
    rw [mem_ball,dist_eq_norm]
    linarith [val y hy]
  have der (y:ℂ) (hy:y∈S) : HasDerivWithinAt (fun a:ℂ=> log (T (q*a)))
      ((deriv T (q*y)*q)/T (q*y)) S y := by
    have a : HasDerivAt (fun x:ℂ=>q*x) q y := by simpa using (hasDerivAt_id y).const_mul q
    exact (((dT y hy).hasDerivAt.comp y a).clog (slit y hy)).hasDerivWithinAt
  have slope (y:ℂ) (hy:y∈S) : ‖(deriv T (q*y)*q)/T (q*y)‖≤2*b*‖q‖/s := by
    have lo := norm_sub_norm_le (1:ℂ) (T (q*y))
    rw [norm_one,norm_sub_rev] at lo
    have lower : 1/2≤‖T (q*y)‖ := by linarith [val y hy]
    have pb : 0≤b := (norm_nonneg _).trans (val y hy)
    rw [norm_div,norm_mul,div_le_iff₀ (by linarith)]
    have h:=mul_le_mul_of_nonneg_right (derivB y hy) (norm_nonneg q)
    have h':=mul_le_mul_of_nonneg_left lower (by positivity : 0≤2*b*‖q‖/s)
    exact h.trans ((le_of_eq (by ring)).trans h')
  exact (convex_closedBall (0:ℂ) (2:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le der slope
    (by simpa [S,mem_closedBall] using hw) (by simpa [S,mem_closedBall] using hz)

/-- Applies to the inner unit with the actual hole polynomial J; root
multiplicities are unrestricted. -/
theorem row_log {N D P Q J:ℂ[X]} {s ε:ℝ} {h:ℕ} (v:Row N D P Q s ε h)
    (mon:J.Monic) (loc:∀y∈J.roots,2*s<‖y‖) {q:ℂ} (small:2*‖q‖≤ s)
    (close:∀u∈closedBall 0 (2*s), ‖-P.eval u/(Q.eval u*J.eval u)-1‖≤5*ε)
    {z w:ℂ} (hz:‖z‖≤2) (hw:‖w‖≤2) :
    let T:=fun u:ℂ=> -P.eval u/(Q.eval u*J.eval u)
    ‖log (T (q*z))-log (T (q*w))‖≤(10*ε*‖q‖/s)*‖z-w‖ := by
  dsimp only
  have nz (y:ℂ) (hy:‖y‖≤2*s) : (Q*J).eval y≠0 := by
    rw [eval_mul]
    exact mul_ne_zero (v.inner_unit y hy).2 (fun e=> (not_lt_of_ge hy) (loc y ((mem_roots mon.ne_zero).mpr e)))
  have ps:=v.positive
  have radius:0<2*s := by linarith
  have reg : DiffContOnCl ℂ (fun u:ℂ=> -P.eval u/(Q.eval u*J.eval u)) (ball 0 (2*s)) := by
    have off (y:ℂ) (hy:y∈closure (ball (0:ℂ) (2*s))) : (Q*J).eval y≠0 := by
      apply nz
      rwa [closure_ball (0:ℂ) radius.ne',mem_closedBall,dist_zero_right] at hy
    have t:DiffContOnCl ℂ (fun y : ℂ=>(-P).eval y/(Q*J).eval y) (ball 0 (2*s)) :=
      ⟨(-P).differentiable.differentiableOn.div (Q*J).differentiable.differentiableOn
        (fun y hy=> off y (subset_closure hy)),(-P).continuous.continuousOn.div (Q*J).continuous.continuousOn off⟩
    simpa only [eval_neg,eval_mul] using t
  simpa only [show (2:ℝ)*(5*ε)=10*ε by ring] using
    shifted ps small (by linarith [v.error.2] : 5*ε≤1/2) reg close hz hw

end XXZ.FusionInnerLogarithm
end
noncomputable section
namespace XXZ.FusionCompressedAngularPhase
open FusionAngularInverse FusionWidePhysical FusionWideEndpoint PhysicalFusionAngularPhase
open PhysicalFusionAngularPhase (signed)

private def total (s : List ℂ) := (s.map (fun z => ‖z‖)).sum

private theorem total_le (s : List ℂ) {a : ℝ} (h : ∀ z∈s, ‖z‖≤a) :
    total s ≤ (s.length:ℝ)*a := by
  induction s with
  | nil => simp [total]
  | cons z zs ih =>
    have hz := h z (by simp)
    have rest := ih (fun _ hb => h _ (List.mem_cons_of_mem _ hb))
    change ‖z‖+total zs ≤ _
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith

private theorem mass_eq (q : ℂ) (ns ds ts : List ℂ) : mass (coefficients q ns ds ts) =
    total (ns.map (q*·))+total ts+total (ds.map (q*·)) := by
  simp [mass,coefficients,signed,total,List.map_map,Function.comp_def,add_assoc]

/-- After expressing the previous row by its six-d-per-row list of
zeros and poles, only the strictly deeper roots enter the new product.
The logarithm of the remaining unit is estimated separately. -/
theorem compressed_log {R : ℝ} {d : ℕ} (m n : Mark)
    (hd : 0<d) (degree : count m+count n=d) (q : ℂ) (ns ds : List ℂ) {xo xi : ℂ}
    (large : 8≤R) (prev : Previous R d ns ds xo xi)
    (deeper : ∀ z∈m.deep++n.deep, ‖z‖≤2*‖q‖)
    (near : 16384*((3*R+1)*‖q‖)≤1) :
    ∀ z : ℂ, ‖z‖≤2 → ∀ w : ℂ, ‖w‖≤2 →
      ‖rowLog d (coefficients q ns ds (m.deep++n.deep)) z-
        rowLog d (coefficients q ns ds (m.deep++n.deep)) w‖ ≤ (1/8192:ℝ)*‖z-w‖ := by
  rcases prev with ⟨number,norm_n,norm_d,_,_⟩
  let ts := m.deep++n.deep
  have count_t : 2*ts.length≤d := by
    simp only [count] at degree
    simp only [ts,List.length_append]
    omega
  have per (xs : List ℂ) (h : ∀ a∈xs, ‖a‖≤R/2) :
      ∀ a∈xs.map (q*·), ‖a‖≤‖q‖*(R/2) := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    rw [norm_mul];exact mul_le_mul_of_nonneg_left (h _ hb) (norm_nonneg _)
  have nsb := per ns norm_n
  have dsb := per ds norm_d
  have b1 := total_le _ nsb
  have b2 := total_le _ dsb
  have b3 := total_le ts deeper
  simp only [List.length_map] at b1 b2
  have counts : (ns.length:ℝ)+ds.length≤6*d := by exact_mod_cast number
  have counts_t : 2*(ts.length:ℝ)≤d := by exact_mod_cast count_t
  have nonneg : 0≤‖q‖*(R/2) := mul_nonneg (norm_nonneg _) (by linarith)
  have bud : mass (coefficients q ns ds ts) ≤ (d:ℝ)*((3*R+1)*‖q‖) := by
    rw [mass_eq]
    nlinarith only [b1,b2,b3,mul_le_mul_of_nonneg_right counts nonneg,
      mul_le_mul_of_nonneg_right counts_t (norm_nonneg q)]
  have prod : 0≤(R-8)*‖q‖ := mul_nonneg (by linarith) (norm_nonneg _)
  have bd : ‖q‖*(R/2)≤1/4 := by nlinarith only [near,prod,norm_nonneg q]
  have td : 2*‖q‖≤1/4 := by nlinarith only [near,prod,norm_nonneg q]
  have small : ∀ x∈coefficients q ns ds ts, ‖x.2‖≤1/4 := by
    intro x hx
    simp only [coefficients,signed,List.mem_append,List.mem_map] at hx
    rcases hx with ⟨a,ha,rfl⟩|⟨a,ha,rfl⟩
    · rcases ha with ha|ha
      · exact (nsb _ (List.mem_map.mpr ha)).trans bd
      · exact (deeper _ ha).trans td
    · exact (dsb _ (List.mem_map.mpr ha)).trans bd
  intro z hz w hw
  apply (rowLog_chord hd (coefficients q ns ds ts) small hz hw).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [div_le_iff₀ (by exact_mod_cast hd)]
  nlinarith only [bud,mul_le_mul_of_nonneg_left near (Nat.cast_nonneg (α:=ℝ) d)]

end XXZ.FusionCompressedAngularPhase
end
noncomputable section
open Polynomial Metric Complex
namespace XXZ.FusionPhysicalAngularStep
open FusionPhysicalShallowShift FusionPhysicalAnnulus FusionPhysicalRowComparison
open FusionWronskianNormalized (Row)
open FusionAngularInverse FusionWidePhysical FusionWideEndpoint PhysicalFusionAngularPhase

/-- The preceding row supplies one and the same hole polynomial and analytic
factor for both the compressed physical G and its logarithmic derivative. -/
theorem from_row {L j:ℕ} {q:ℂ} (nq:q≠0) {xs:Layers} {A P:ℂ[X]} {s ε:ℝ}
    (row:Row (N j q A P xs) (D L j q xs) (mainNum L j q xs) (mainDen j q xs) s ε (order q j xs))
    (small:2*‖q‖≤ s) :
    ∃ J:ℂ[X], J.Monic ∧ J.eval 0= -1 ∧ J.roots=FusionWronskianRootShell.shell (N j q A P xs) s s⁻¹ ∧
      (∀ y:ℂ, ‖q*y‖≤2*s → G L q y ((j:ℤ)+1) xs =
        J0 J (q*y)*Xi L q (q*y) j xs J/(innerFactor q (q*y) j xs*middle (q*y) ((j:ℤ)+1) xs)) ∧
      (∀ z:ℂ, ‖z‖≤2 → ∀ w:ℂ, ‖w‖≤2 →
        ‖log (Xi L q (q*z) j xs J)-log (Xi L q (q*w) j xs J)‖ ≤
          (10*ε*‖q‖/s)*‖z-w‖) := by
  obtain ⟨J,mon,at0,roots,loc,close,next⟩:=FusionPhysicalInnerComparison.normalized_next nq row
  refine ⟨J,mon,at0,roots,next,?_⟩
  intro z hz w hw
  have co (u:ℂ) (hu:u∈closedBall 0 (2*s)) := (close u (by simpa [mem_closedBall] using hu)).1
  simp_rw [FusionPhysicalInnerComparison.xi_eq L j q _ xs J at0] at co ⊢
  exact FusionInnerLogarithm.row_log row mon (fun y h=>(loc y h).1) small co hz hw

/-- The two logarithms together control the inverse angular coordinate. -/
theorem small_log {d : ℕ} (hd:0<d) {T g:ℂ→ℂ} {q:ℂ} {s ε:ℝ}
    (local_part:∀z:ℂ, ‖z‖≤2 → ∀w:ℂ,‖w‖≤2 → ‖g z-g w‖≤(1/8192:ℝ)*‖z-w‖)
    (previous:∀z:ℂ, ‖z‖≤2 → ∀w:ℂ,‖w‖≤2 →
      ‖log (T (q*z))-log (T (q*w))‖≤(10*ε*‖q‖/s)*‖z-w‖)
    (budget:10*ε*‖q‖/s ≤ d/8192) :
    SmallLog (fun y : ℂ=> g y+log (T (q*y))/(d:ℂ)) := by
  intro z hz w hw
  have dp:0<(d:ℝ) := by exact_mod_cast hd
  have p:=le_trans (previous z hz w hw) (mul_le_mul_of_nonneg_right budget (norm_nonneg (z-w)))
  have b:‖log (T (q*z))/(d:ℂ)-log (T (q*w))/(d:ℂ)‖≤(1/8192:ℝ)*‖z-w‖ := by
    rw [←sub_div,norm_div,Complex.norm_natCast,div_le_iff₀ dp]
    linarith
  rw [add_sub_add_comm]
  have e:=(norm_add_le _ _).trans (add_le_add (local_part z hz w hw) b)
  linarith only [e]
end XXZ.FusionPhysicalAngularStep
