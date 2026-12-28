import StringsIX.OppIXOpenPair

/-! Apply the reflected exchange in Pass.regroup to the two distinct
arguments in (K). Their sum is fixed, so the exchange coefficients
are exactly those of the unperturbed problem. Only the two boundary
weights in Data.weight will vary with the spectral displacement. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp
open AnnalsGibbs AnnalsGibbs.Inversion.Reorder
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm
open Complex Filter Matrix Finset
open scoped Topology
set_option maxHeartbeats 920000
variable {M L : ℕ} {η u G z : ℂ}

theorem fixed_argument (M : ℕ) (η u z : ℂ) :
    (u+η+z/4) - reflected M η (u-z/4) = u+η - reflected M η u := by
  unfold reflected
  ring

theorem fixed_crossed (M : ℕ) (η u z : ℂ) :
    crossed M M η (u+η+z/4) (u-z/4) = crossed M M η (u+η) u := by
  rw [crossed,crossed,fixed_argument]

def leftI (t : Terms M M) : DoubleIndex M M :=
  let (i,_,_,_,q,_) := t
  (i,q.2)
def leftJ (t : Terms M M) : DoubleIndex M M :=
  let (_,j,_,_,_,p) := t
  (j,p.2)
def rightI (t : Terms M M) : DoubleIndex M M :=
  let (_,_,_,l,_,p) := t
  (p.1,l)
def rightJ (t : Terms M M) : DoubleIndex M M :=
  let (_,_,k,_,q,_) := t
  (q.1,k)

def rev (L : ℕ) (η u G : ℂ) (t : Terms M M) (z : ℂ) :=
  Opp.pair M L η u G z Fin.revPerm (leftI t) (leftJ t)
def fwd (L : ℕ) (η u G : ℂ) (t : Terms M M) (z : ℂ) :=
  Opp.pair M L η u G z 1 (rightI t) (rightJ t)

def shiftedProduct (L : ℕ) (a : Data M M) (z : ℂ) : Product.Physical L :=
  (a.c * ((a.g^L)⁻¹)^2) •
    (transfer L a.η (a.v+a.η+z/4) a.a * transfer L a.η (a.v-z/4) a.b)

theorem reorder (L : ℕ) {a : Data M M} (ha : a.Valid) (hz : (a.v-z/4).re ≠ 0) :
    shiftedProduct L a z =
      ∑ t, a.weight t • (rev L a.η a.v a.g t z * fwd L a.η a.v a.g t z) := by
  have hx : (a.v+a.η+z/4 - reflected M a.η (a.v-z/4)).re ≠ 0 := by
    rw [fixed_argument]
    exact Data.off ha
  rw [shiftedProduct,Inversion.Reorder.transfer,Inversion.Reorder.transfer]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum,smul_mul_assoc,mul_smul_comm,regroup L ha.1 ha.2.1 hz hx,
    fixed_crossed,Finset.smul_sum,smul_smul,Fintype.sum_prod_type,Data.weight,
    rev,fwd,Opp.pair,leftI,leftJ,rightI,rightJ]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ =>
    sum_congr rfl fun l _ => sum_congr rfl fun q _ => sum_congr rfl fun r _ =>
    sum_congr rfl fun p _ => sum_congr rfl fun s _ => ?_
  congr 1
  ring

def term (L : ℕ) (η u G : ℂ) (k : Terms M M → ℂ → ℂ) (t : Terms M M) (z : ℂ) :=
  k t z • (rev L η u G t z * fwd L η u G t z)

def series (L : ℕ) (η u G : ℂ) (k : Terms M M → ℂ → ℂ) (z : ℂ) :=
  ∑ t, term L η u G k t z

/-- Boundary derivative, reverse-pass derivative and forward-pass
derivative, with Ld subtracted from each of the latter two. -/
def insertion (L : ℕ) (η u G d : ℂ) (k : Terms M M → ℂ → ℂ) (t : Terms M M) :=
  deriv (k t) 0 • (rev L η u G t 0 * fwd L η u G t 0) +
  k t 0 • (Opp.error M L η u G d Fin.revPerm (leftI t) (leftJ t) * fwd L η u G t 0 +
    rev L η u G t 0 * Opp.error M L η u G d 1 (rightI t) (rightJ t))

variable {k : Terms M M → ℂ → ℂ}

theorem term_derivative (L : ℕ) (η u G : ℂ) (hk : ∀ t, DifferentiableAt ℂ (k t) 0)
    (t : Terms M M) (x y : Bits L) :
    let A := rev L η u G t
    let B := fwd L η u G t
    HasDerivAt (fun z => term L η u G k t z x y)
      ((deriv (k t) 0 • (A 0 * B 0) + k t 0 • (derivM A * B 0 + A 0 * derivM B)) x y) 0 :=
  derivM_smul_mul (rev L η u G t) (fwd L η u G t) (hk t)
    (pair_diff M L η u G Fin.revPerm (leftI t) (leftJ t))
    (pair_diff M L η u G 1 (rightI t) (rightJ t)) x y

theorem term_diff (L : ℕ) (η u G : ℂ) (hk : ∀ t, DifferentiableAt ℂ (k t) 0)
    (t : Terms M M) (x y : Bits L) :
    DifferentiableAt ℂ (fun z => term L η u G k t z x y) 0 :=
  (term_derivative L η u G hk t x y).differentiableAt

theorem series_diff (L : ℕ) (η u G : ℂ) (hk : ∀ t, DifferentiableAt ℂ (k t) 0)
    (x y : Bits L) : DifferentiableAt ℂ (fun z => series L η u G k z x y) 0 := by
  simp only [series,Matrix.sum_apply]
  exact (HasDerivAt.fun_sum (u:=univ) fun t _ => term_derivative L η u G hk t x y).differentiableAt

theorem term_error (L : ℕ) (η u G d : ℂ) (hk : ∀ t, DifferentiableAt ℂ (k t) 0)
    (t : Terms M M) :
    derivM (term L η u G k t) - ((2:ℂ)*L*d) • term L η u G k t 0 =
      insertion L η u G d k t := by
  let A := rev L η u G t
  let B := fwd L η u G t
  have e : derivM (term L η u G k t) =
      deriv (k t) 0 • (A 0 * B 0) + k t 0 • (derivM A * B 0 + A 0 * derivM B) := by
    ext x y
    exact (term_derivative L η u G hk t x y).deriv
  rw [e]
  exact center_two (A 0) (B 0) (derivM A) (derivM B) (k t 0) (deriv (k t) 0) d

theorem series_error (L : ℕ) (η u G d : ℂ) (hk : ∀ t, DifferentiableAt ℂ (k t) 0) :
    derivM (series L η u G k) - ((2:ℂ)*L*d) • series L η u G k 0 =
      ∑ t, insertion L η u G d k t := by
  unfold series
  rw [derivM_sum (term L η u G k) (term_diff L η u G hk),Finset.smul_sum,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun t _ => term_error L η u G d hk t

#print axioms XXZ.StringsIX.Resonance.Opp.fixed_argument
#print axioms XXZ.StringsIX.Resonance.Opp.fixed_crossed
#print axioms XXZ.StringsIX.Resonance.Opp.reorder
#print axioms XXZ.StringsIX.Resonance.Opp.term_derivative
#print axioms XXZ.StringsIX.Resonance.Opp.series_diff
#print axioms XXZ.StringsIX.Resonance.Opp.term_error
#print axioms XXZ.StringsIX.Resonance.Opp.series_error
end XXZ.StringsIX.Resonance.Opp
end
