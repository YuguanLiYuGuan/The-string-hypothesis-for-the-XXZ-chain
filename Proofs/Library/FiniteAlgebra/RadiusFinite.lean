import XXZ.PhaseThreeRadiusAngular
import XXZ.PhaseThreeRadiusRows
import XXZ.PhaseThreeTangentFinish
import Mathlib.Analysis.Matrix.Spectrum

noncomputable section

section
/-! Ordinary holes and the negative endpoint. From the 4.19 modules
FusionPhysicalEndpointHoles, FusionPhysicalRealEndpointHoles,
FusionPhysicalEndpointCharacter and FusionPhysicalRealSignedPair.
Once the normalized square has nonzero real part, the continuous
projection z ↦ Re z + Im z never vanishes. This suffices for the
last comparison without selecting another branch of the square root. -/
open Polynomial Set Filter Complex Metric Topology
open scoped ComplexConjugate
namespace XXZ.Arithmetic.Exterior.Ordinary

/-- Choose the member of each inversion pair in the upper half-plane. -/
def factor (a:ℂ):ℂ := if 0<a.im then (1+a)/exp (log a/2) else 1

def value (H:ℂ[X]):ℂ := (H.roots.map factor).prod

private theorem local_factor {a:ℂ} (nr:a.im≠0):ContinuousAt factor a:=by
  rcases lt_or_gt_of_ne nr with h|h
  · apply (continuousAt_const (y:=(1:ℂ))).congr_of_eventuallyEq
    filter_upwards [continuous_im.continuousAt.eventually (Iio_mem_nhds h)] with b hb
    exact ite_eq_right (not_lt_of_gt (show b.im<0 from hb))
  · have r : ContinuousAt (fun z : ℂ => (1+z)/exp (log z/2)) a :=
      (continuousAt_const.add continuousAt_id).div
        ((continuousAt_id.clog (mem_slitPlane_iff.mpr (Or.inr h.ne'))).div_const _).cexp
        (exp_ne_zero _)
    apply r.congr_of_eventuallyEq
    filter_upwards [continuous_im.continuousAt.eventually (Ioi_mem_nhds h)] with b hb
    exact ite_eq_left (show 0<b.im from hb)


/-- Inversion, including multiplicities, gives the exact endpoint square. -/
theorem square {H:ℂ[X]} (mon:H.Monic) (inv:H.roots.map Inv.inv=H.roots)
    (nr:∀a∈H.roots,a.im≠0) : (value H)^2=H.eval (-1) := by
  let u (a:ℂ):ℂ:=if 0<a.im then -1-a else 1
  let v (a:ℂ):ℂ:=if 0<a.im then -1-a⁻¹ else 1
  have zne (a:ℂ) (h:a.im≠0):a≠0:=by rintro rfl; exact h rfl
  have sq (a:ℂ) (ha:a∈H.roots):factor a*factor a=u a*v a:=by
    by_cases h:0<a.im
    · simp only [factor,u,v,ite_eq_left h,div_mul_div_comm,←exp_add,show log a/2+log a/2=log a by ring,exp_log (zne a (nr a ha))]
      field_simp [zne a (nr a ha)];ring
    · simp [factor,u,v,h]
  have flip (a:ℂ) (ha:a∈H.roots):u a*v a⁻¹=(-1:ℂ)-a:=by
    have pa:=Complex.normSq_pos.mpr (zne a (nr a ha))
    rcases lt_or_gt_of_ne (nr a ha) with lo|hi
    · have h:0<a⁻¹.im:=by rw [inv_im]; exact div_pos (neg_pos.mpr lo) pa
      simp only [u,v,ite_eq_right (not_lt_of_gt lo),ite_eq_left h,inv_inv,one_mul]
    · have h:¬0<a⁻¹.im:=by rw [inv_im];exact not_lt.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hi.le) pa.le)
      simp only [u,v,ite_eq_left hi,ite_eq_right h,mul_one]
  have prod (f g:ℂ→ℂ) (eq:∀a∈H.roots,f a=g a):(H.roots.map f).prod=(H.roots.map g).prod:=
    congrArg Multiset.prod (Multiset.map_congr rfl eq)
  have other:(H.roots.map v).prod=(H.roots.map (fun a=>v a⁻¹)).prod:=by
    simpa [Multiset.map_map,Function.comp_def] using congrArg (fun m:Multiset ℂ=>(m.map v).prod) inv.symm
  calc
    _ = (H.roots.map (fun a=>factor a*factor a)).prod:=by rw [Multiset.prod_map_mul,pow_two]; rfl
    _ = (H.roots.map u).prod*(H.roots.map v).prod:=(prod _ _ sq).trans (Multiset.prod_map_mul ..)
    _ = (H.roots.map (fun a=>(-1:ℂ)-a)).prod:=by rw [other,←Multiset.prod_map_mul];exact prod _ _ flip
    _ = _ := ((IsAlgClosed.splits H).eval_eq_prod_roots_of_monic mon (-1)).symm

/-- The roots can collide in either open half-plane. Continuity follows by
descending a symmetric product from the compact space of numbered roots. -/
theorem continuous {Y:Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    {m:ℕ} (H:Y→ℂ[X]) (mon:∀x,(H x).Monic) (deg:∀x,(H x).natDegree=m)
    (coeff:∀i,Continuous (fun x=>(H x).coeff i)) (nr:∀x,∀a∈(H x).roots,a.im≠0):
    Continuous (fun x=>value (H x)):=by
  classical
  apply descend H mon deg coeff
  let f (p:Y × (Fin m→ℂ)):=∏i,factor (p.2 i)
  have id (p:Y × (Fin m→ℂ)) (hp:H p.1=∏ i,(X-C (p.2 i))):value (H p.1)=f p:=by
    rw [value,hp,roots_tuple]
    simp only [f,Finset.prod_eq_multiset_prod,Multiset.map_map,Function.comp_def]
  intro p hp
  have cont:ContinuousAt f p:=by
    apply tendsto_finsetProd
    intro i _
    have mem:p.2 i∈(H p.1).roots:=by rw [hp,roots_tuple];simp
    exact (local_factor (nr _ _ mem)).tendsto.comp (((continuous_apply i).comp continuous_snd).continuousAt.tendsto)
  exact cont.continuousWithinAt.congr (fun v hv=>id v hv) (id p hp)

private def halfRoot (z:ℂ):ℂ:=exp (log z/2)

private theorem conjugate_two:conj (2:ℂ)=2:=by
  rw [show (2:ℂ)=1+1 by norm_num,map_add,map_one]

private theorem factor_upper {z:ℂ} (h:0<z.im): factor z=halfRoot z+(halfRoot z)⁻¹:=by
  have nz:z≠0:=by rintro rfl;exact (lt_irrefl _ h)
  have s:(halfRoot z)^2=z:=by
    rw [halfRoot,pow_two,←exp_add,show log z/2+log z/2=log z by ring,exp_log nz]
  rw [factor,ite_eq_left h]
  change (1+z)/halfRoot z=_
  calc
    _=(1+(halfRoot z)^2)/halfRoot z:=congrArg (fun v=>(1+v)/halfRoot z) s.symm
    _=_:=by field_simp [show halfRoot z≠0 from exp_ne_zero _];ring

private theorem positive_re (z:ℂ) : 0<(factor z).re:=by
  by_cases h:0<z.im
  · rw [factor_upper h,add_re,inv_re]
    have b:0<(halfRoot z).re:=by
      rw [halfRoot,exp_re,div_ofNat_im,log_im]
      apply mul_pos (Real.exp_pos _)
      apply Real.cos_pos_of_mem_Ioo
      constructor
      · linarith [neg_pi_lt_arg z]
      · linarith [arg_lt_pi_iff.mpr (Or.inr h.ne')]
    exact add_pos_of_pos_of_nonneg b (div_nonneg b.le (normSq_nonneg _))
  · simp [factor,h]

private def reflect (a:ℂ):ℂ:=(conj a)⁻¹

private theorem reflected {a:ℂ} (nr:a.im≠0) : factor (reflect a)=conj (factor a):=by
  have nz:a≠0:=by rintro rfl;exact nr rfl
  have sq:0<normSq (conj a):=normSq_pos.mpr (by simpa using nz)
  have im:(reflect a).im=a.im/normSq (conj a):=by simp [reflect,inv_im]
  by_cases h:0<a.im
  · rw [factor_upper h,factor_upper (im ▸ div_pos h sq)]
    have hroot:halfRoot (reflect a)=(conj (halfRoot a))⁻¹:=by
      have neg:(conj a).arg≠Real.pi:=(arg_lt_pi_iff.mpr (Or.inr (by simpa using nr))).ne
      rw [reflect,halfRoot,log_inv _ neg,log_conj _ (arg_lt_pi_iff.mpr (Or.inr nr)).ne,neg_div,exp_neg]
      congr 1
      rw [halfRoot,←exp_conj]
      simp [conjugate_two]
    simp [hroot,add_comm]
  · have h':¬0<(reflect a).im:=by rw [im];exact not_lt.mpr (div_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) sq.le)
    simp [factor,h,h']

/-- For a real reciprocal polynomial with no real roots the canonical
upper-half-plane product is positive, even for roots off the unit circle. -/
theorem positive {H:ℂ[X]} (real:H.map (starRingEnd ℂ)=H)
    (rec:H.roots.map Inv.inv=H.roots) (nr:∀a∈H.roots,a.im≠0) :
    ∃v:ℝ,0<v ∧ value H=(v:ℂ) := by
  have conjRoots:H.roots.map conj=H.roots:=by
    calc
      _=(H.map (starRingEnd ℂ)).roots:=((IsAlgClosed.splits H).roots_map (starRingEnd ℂ)).symm
      _=_:=congrArg Polynomial.roots real
  have same:H.roots.map reflect=H.roots:=by
    change H.roots.map (Inv.inv ∘ conj)=_
    rw [←Multiset.map_map,conjRoots,rec]
  let g (a:ℂ):=log (factor a)
  have e (a:ℂ) (ha:a∈H.roots):g (reflect a)=conj (g a):=by
    dsimp only [g]
    rw [reflected (nr a ha),log_conj _ (arg_lt_pi_iff.mpr (Or.inl (positive_re _).le)).ne]
  let s:=(H.roots.map g).sum
  have fixed:conj s=s:=by
    dsimp [s]
    rw [map_multiset_sum,Multiset.map_map]
    calc
      _=(H.roots.map (g ∘ reflect)).sum:=congrArg Multiset.sum (Multiset.map_congr rfl (fun a ha=>(e a ha).symm))
      _=_:=by rw [←Multiset.map_map,same]
  obtain ⟨u,eu⟩:=conj_eq_iff_real.mp fixed
  refine ⟨Real.exp u,Real.exp_pos _,?_⟩
  rw [ofReal_exp,←eu]
  dsimp [s]
  rw [Complex.exp_multiset_sum,Multiset.map_map]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun a _=>
    (exp_log (show factor a≠0 by intro z;have:=positive_re a;rw [z] at this;exact (lt_irrefl _ this))).symm)

theorem nonzero {H : ℂ[X]} (mon : H.Monic) (inv : H.roots.map Inv.inv = H.roots)
    (nr : ∀ z ∈ H.roots, z.im ≠ 0) : value H ≠ 0 := by
  intro bad
  have eq := square mon inv nr
  rw [bad,zero_pow (by decide)] at eq
  exact nr _ ((mem_roots mon.ne_zero).mpr eq.symm) (by simp)

def power (η : ℂ) (m : ℕ) := (Complex.I*exp (-η/2))^m

theorem power_sq (η : ℂ) (m : ℕ) : (power η m)^2 = (-exp (-η))^m := by
  rw [power,←pow_mul,Nat.mul_comm,pow_mul,mul_pow,I_sq,
    pow_two,←exp_add,show -η/2 + -η/2 = -η by ring,neg_one_mul]

/-- This is the condition on an even row after removing the compulsory
factor X−1. In the old proof F is the product at −1 divided by the
product over deeper roots. At a real point it is a positive real
multiple of the corresponding Baxter evaluation. -/
def EvenFamily (m k : ℕ) (a : ℂ) (x y : ℝ) (T T' : ℂ[X]) : Prop :=
  ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : CompactSpace Y)
      (_ : PreconnectedSpace Y) (H : Y → ℂ[X]) (η F : Y → ℂ) (l r : Y),
    Continuous η ∧ Continuous F ∧ η l = a ∧ η r = a ∧
    (∀ t, (H t).Monic) ∧ (∀ t, (H t).natDegree = k) ∧
    (∀ i, Continuous fun t => (H t).coeff i) ∧
    (∀ t, (H t).roots.map Inv.inv = (H t).roots) ∧
    (∀ t, ∀ z ∈ (H t).roots, z.im ≠ 0) ∧
    (∀ t, ((F t)^2/((-exp (-η t))^m * (H t).eval (-1))).re ≠ 0) ∧
    (H l).map (starRingEnd ℂ) = H l ∧ (H r).map (starRingEnd ℂ) = H r ∧
    (X - C 1) * H l ∣ T ∧ (X - C 1) * H r ∣ T' ∧
    (∃ c : ℝ, 0 < c ∧ F l = ((c*x:ℝ):ℂ)) ∧ (∃ d : ℝ, 0 < d ∧ F r = ((d*y:ℝ):ℂ))

private theorem fixed_sign {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y]
    {g : Y → ℂ} (cg : Continuous g) (sq : ∀ t, ((g t)^2).re ≠ 0) (u v : Y) :
    0 < ((g u).re + (g u).im) * ((g v).re + (g v).im) := by
  let f (x : Y) := (g x).re + (g x).im
  have cf : Continuous f := (continuous_re.comp cg).add (continuous_im.comp cg)
  have nz (t : Y) : f t ≠ 0 := by
    intro h
    apply sq t
    rw [pow_two,mul_re,eq_neg_of_add_eq_zero_left h,neg_mul_neg]
    ring
  change 0 < f u * f v
  rcases lt_or_gt_of_ne (nz u) with h|h
  · apply mul_pos_of_neg_of_neg h
    by_contra! bad
    obtain ⟨t,e⟩ := intermediate_value_univ u v cf (show 0 ∈ Icc (f u) (f v) from ⟨h.le,bad⟩)
    exact nz t e
  · apply mul_pos h
    by_contra! bad
    obtain ⟨t,e⟩ := intermediate_value_univ v u cf (show 0 ∈ Icc (f v) (f u) from ⟨bad,h.le⟩)
    exact nz t e

private theorem ratio {x y c d : ℝ} {p : ℂ} (hc : 0 < c) (hd : 0 < d)
    (h : 0 < ((((c*x:ℝ):ℂ) * p).re + (((c*x:ℝ):ℂ) * p).im) *
      ((((d*y:ℝ):ℂ) * p).re + (((d*y:ℝ):ℂ) * p).im)) : 0 < x/y := by
  simp only [mul_re,mul_im,ofReal_re,ofReal_im,zero_mul,sub_zero,add_zero] at h
  have h' : 0 < (x*y)*(c*d*(p.re+p.im)^2) := by convert h using 1;ring
  have pos := pos_of_mul_pos_left h' (by positivity)
  rcases mul_pos_iff.mp pos with a|b
  · exact div_pos a.1 a.2
  · exact div_pos_of_neg_of_neg b.1 b.2

theorem EvenFamily.oriented {m k : ℕ} {a : ℂ} {x y : ℝ} {T T' : ℂ[X]}
    (h : EvenFamily m k a x y T T') : 0 < x/y := by
  obtain ⟨Y,_,_,_,_,H,η,F,l,r,ce,cf,el,er,mon,deg,cc,inv,nr,sq,
    reL,reR,_,_,⟨c,hc,left⟩,⟨d,hd,right⟩⟩ := h
  let g (t : Y) := F t / (power (η t) m * value (H t))
  have cg : Continuous g := by
    have cp : Continuous fun t => power (η t) m := by unfold power;fun_prop
    exact cf.div (cp.mul (continuous H mon deg cc nr)) (fun t => mul_ne_zero
      (pow_ne_zero _ (mul_ne_zero I_ne_zero (exp_ne_zero _))) (nonzero (mon t) (inv t) (nr t)))
  have s (t : Y) : ((g t)^2).re ≠ 0 := by
    unfold g
    rw [div_pow,mul_pow,power_sq,square (mon t) (inv t) (nr t)]
    exact sq t
  obtain ⟨u,hu,lu⟩ := positive reL (inv l) (nr l)
  obtain ⟨v,hv,rv⟩ := positive reR (inv r) (nr r)
  have gl : g l = (((c/u)*x:ℝ):ℂ)*(power a m)⁻¹ := by
    unfold g
    rw [left,lu,el]
    push_cast
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have gr : g r = (((d/v)*y:ℝ):ℂ)*(power a m)⁻¹ := by
    unfold g
    rw [right,rv,er]
    push_cast
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have ok := fixed_sign cg s l r
  rw [gl,gr] at ok
  exact ratio (div_pos hc hu) (div_pos hd hv) ok

end XXZ.Arithmetic.Exterior.Ordinary
end

section
/-! Reality of the two endpoint readings in
FusionPhysicalCompatibleRowSign.finite. The Baxter matrix evaluated at
a real argument is symmetric by commutativity of the transfer coefficients,
and real because its normalized numerators are integral. -/
open Matrix Polynomial Complex
namespace XXZ.Arithmetic.Exterior
open Step33 Step37 Step61.Fixed.Comparison Step61.Fixed.Anchor
variable {n : ℕ}

theorem symmetric_value {η : ℂ} (sm : ‖exp (-η)‖ < 1) (x : ℂ) :
    (value n η x).transpose = value n η x := by
  have h := value_mem n sm x
  unfold fcAlgebra at h
  apply grm_adjoin_transpose _ _ _ _ h
  · rintro _ ⟨j,rfl⟩
    rw [←Matrix.transpose_map,grm_transferCoeff_transpose]
  · intro A hA B hB
    exact commutes (x:=2*cosh η) (Algebra.subset_adjoin hA) (Algebra.subset_adjoin hB)

private theorem numeric_real (a : ℝ) (P : ℤ[X]) :
    star (numericC (exp (-(a:ℂ))) P) = numericC (exp (-(a:ℂ))) P := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => rw [map_add,star_add,hp,hq]
  | monomial k c =>
    rw [numericC,coe_eval₂RingHom,eval₂_monomial]
    simp [←Complex.ofReal_neg,←Complex.ofReal_exp]

theorem hermitian_value {a : ℝ} (ha : 0 < a) (x : ℝ) :
    (value n a x).IsHermitian := by
  apply Matrix.ext
  intro i j
  have e : value n a x j i = value n a x i j :=
    congrArg (fun B => B i j) (symmetric_value (n:=n) (norm_exp_small ha) x)
  rw [Matrix.conjTranspose_apply,e,value_sum n (norm_exp_small ha)]
  have entry (k : ℕ) :
      star (normalizedBaxter n (exp (-(a:ℂ))) k i j) =
        normalizedBaxter n (exp (-(a:ℂ))) k i j := by
    let q := exp (-(a:ℂ))
    change star ((numericC q (denominator n k))⁻¹ * numericC q (cleared n k i j)) =
      (numericC q (denominator n k))⁻¹ * numericC q (cleared n k i j)
    unfold q
    rw [star_mul,star_inv₀,numeric_real,numeric_real,mul_comm]
  have real : star (x:ℂ) = x := by simp
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,star_sum,
    star_mul,star_pow,real,entry]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem baxter_real (p : Line n) (x : ℝ) :
    ((p.baxter x).re:ℂ) = p.baxter x := by
  have e : p.baxter x ∈ spectrum ℂ (value n p.η x) := by
    apply (WallExchange.spectrum_mulVec_iff _ _).mpr
    refine ⟨p.v,p.ne,?_⟩
    rw [value_real n p.pos]
    exact p.eigen_A x
  rw [(hermitian_value p.pos x).spectrum_eq_image_range] at e
  obtain ⟨z,_,hz⟩ := e
  change (z:ℂ) = p.baxter x at hz
  rw [←hz,Complex.ofReal_re]

theorem end_real (p : Line n) (j : Fin (2*n)) :
    ((endValue j p).re:ℂ) = endValue j p := by
  simpa only [endValue,Line.q,Complex.ofReal_neg,Complex.ofReal_pow,Complex.ofReal_exp]
    using baxter_real p (-(Real.exp (-p.η)^(j.val+1+1)))

theorem direction (p t : Line n) (j : Fin (2*n))
    (h : 0 < (endValue j p).re / (endValue j t).re) :
    0 ≤ (endValue j p / endValue j t).re := by
  have e := Complex.ofReal_div (endValue j p).re (endValue j t).re
  rw [end_real,end_real] at e
  rw [←e,Complex.ofReal_re]
  exact h.le

end XXZ.Arithmetic.Exterior
end

section
/-! The finite scalar inputs of Step 11. The region for continuation
is closed at 2⁻³². Only the real endpoint must be sufficiently small
for the fixed length. The three estimates below are assumptions. -/
open Complex Filter Polynomial
namespace XXZ.Arithmetic.Exterior
open Step61.Fixed.Comparison Step61.Fixed.Anchor Step37
open FusionPhysicalFrozenShift
open FusionPhysicalFrozenGrid (rowSize)
open FusionPhysicalAnnulus (edge shiftP)
open Fused.AtSign (P D N U)
variable {n : ℕ} {b : ℂ} {p t : ℕ → Line n}

/-- Numerator after clearing the bare summands. The polynomial B
need not have zero constant term, since adding any multiple of A
by a scalar leaves the bracket unchanged. -/
def numerator (n : ℕ) (q : ℂ) (A B : ℂ[X]) (r : ℕ) : ℂ[X] :=
  let j := r+1
  let x := shiftP q (-(edge j)) A
  let y := shiftP q (edge j) A
  C ((-2:ℂ)⁻¹ * q^((j+1)*(2*n))) *
    (D q j * U j * (shiftP q (-(edge j)) B * y - shiftP q (edge j) B * x) +
      N q j * (x*y))

def cells (f : Fin (2*n) → ℤ) (r : ℕ) :=
  rowSize f r - rowSize f ((r:ℤ)+2) + 2 * height f (r+1)

def countHoles (f : Fin (2*n) → ℤ) (r : ℕ) :=
  2 * height f (r+1) + if Even (r+1) then 1 else 0

theorem cells_eq (s : Sheet p) (j : Fin (2*n)) :
    cells s.f j.val = gridSize s.shape j := by
  rw [cells,ShapeData.sizes s.data,Nat.add_sub_cancel_left,gridSize,
    show H s.shape j = height s.f (j.val+1) from ShapeData.tail s.data s.total j]
  rfl

theorem countHoles_eq (s : Sheet p) (j : Fin (2*n)) :
    countHoles s.f j.val = holes s j := by
  rw [countHoles,holes,show H s.shape j = height s.f (j.val+1) from
    ShapeData.tail s.data s.total j]
  simp [evenRow,Nat.even_iff]

def sample (q : ℂ) (A : ℂ[X]) (r : ℕ) := (A.eval (-(q^(r+1+1)))).re

structure PairAt (n : ℕ) (f : Fin (2*n) → ℤ) (a : ℝ) (A B A' B' : ℂ[X]) : Prop where
  positive : 0 < a
  tiny : ‖exp (-(a:ℂ))‖ ≤ 1/2^200
  seed : Seed (exp (-(a:ℂ))) A f
  across : Across n a A A'
  left : WronskianFusionEndpoint.ClearedWronskian (2*n) (exp (-(a:ℂ))) A B
  right : WronskianFusionEndpoint.ClearedWronskian (2*n) (exp (-(a:ℂ))) A' B'
  left_real : ∀ x : ℝ, ((A.eval (x:ℂ)).re:ℂ) = A.eval (x:ℂ)
  right_real : ∀ x : ℝ, ((A'.eval (x:ℂ)).re:ℂ) = A'.eval (x:ℂ)

/-- StepElevenRadialBound, StepElevenOddBound and StepElevenSignsBound,
restricted to two real points in the compact preconnected family. -/
structure Continuation (n : ℕ) : Prop where
  radial : RadialEstimate n
  angular : ∀ (f : Fin (2*n) → ℤ) (r : ℕ), 0 < height f (r+1) →
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ {a A B A' B'}, PairAt n f a A B A' B' → ‖exp (-(a:ℂ))‖ < δ →
        Moving (countHoles f r) (numerator n (exp (-(a:ℂ))) A B r)
          (numerator n (exp (-(a:ℂ))) A' B' r) ε
  sign : ∀ (f : Fin (2*n) → ℤ) (r : ℕ), Even (r+1) → 0 < height f (r+1) →
    ∃ δ : ℝ, 0 < δ ∧ ∀ {a A B A' B'}, PairAt n f a A B A' B' →
      ‖exp (-(a:ℂ))‖ < δ →
      Clear (cells f r) (numerator n (exp (-(a:ℂ))) A B r) →
      sample (exp (-(a:ℂ))) A' r ≠ 0 →
      Ordinary.EvenFamily (rowSize f ((r:ℤ)+1)) (2*height f (r+1)) a
        (sample (exp (-(a:ℂ))) A r) (sample (exp (-(a:ℂ))) A' r)
        (numerator n (exp (-(a:ℂ))) A B r) (numerator n (exp (-(a:ℂ))) A' B' r)

private theorem input (s : Sheet p) (hn : 0 < n) (hb : ‖exp (-b)‖ ≤ 1/4294967296)
    (h : ∀ i, Joined b (p i) (t i)) :
    ∀ᶠ i in atTop, PairAt n s.f (p i).η (Fused.familyA p i) (Fused.companion (p i))
      (Fused.familyA t i) (Fused.companion (t i)) := by
  have tiny {δ : ℝ} (hd : 0 < δ) : ∀ᶠ i in atTop, ‖(p i).q‖ ≤ δ :=
    (s.small.norm.eventually_lt_const (by rwa [norm_zero] : ‖(0:ℂ)‖ < δ)).mono fun _ lt => lt.le
  filter_upwards [actual_seed s,tiny (δ:=1/2^200) (by positivity)] with i seed small
  refine ⟨(p i).pos,small,seed,(h i).across hn hb,Fused.physical_wronskian (p i),?_,
    baxter_real (p i),baxter_real (t i)⟩
  have wr := Fused.physical_wronskian (t i)
  rw [←(h i).q_eq] at wr
  exact wr

theorem Continuation.rows (e : Continuation n) (hn : 0 < n)
    (hb : ‖exp (-b)‖ ≤ 1/4294967296) : RowComparison n b := by
  constructor
  · intro p t s u joined
    have hp := input s hn hb joined
    have rad := hp.mono fun _ hi => hi.seed.radial_of_same (hi.across.seed e.radial hi.seed)
    have hs := common_shape s u (fun i => (joined i).q_eq) rad.frequently
    apply occupied_of_paired s u hs
    intro j _ hpos ε hε
    rw [show H s.shape j = height s.f (j.val+1) from ShapeData.tail s.data s.total j] at hpos
    obtain ⟨δ,hd,hδ⟩ := e.angular s.f j.val hpos ε hε
    apply Filter.Eventually.frequently
    filter_upwards [hp,s.small.norm.eventually_lt_const
      (by rwa [norm_zero] : ‖(0:ℂ)‖ < δ)] with i hi lt
    have a := (hδ hi lt).pair
    change closeZeros (countHoles s.f j.val) (P (p i) (j.val+1))
      (numerator n (p i).q (Fused.familyA t i) (Fused.companion (t i)) j.val) ε at a
    rw [countHoles_eq,(joined i).q_eq] at a
    exact a
  · intro p t s _ joined j hm live nz
    obtain ⟨δ,hd,hδ⟩ := e.sign s.f j.val (ShapeData.regular s.data (r:=j.val) hm) live
    apply Filter.Eventually.frequently
    filter_upwards [input s hn hb joined, nz, clear_eventually s j hm,
      s.small.norm.eventually_lt_const (by rwa [norm_zero] : ‖(0:ℂ)‖ < δ)] with i hi ne cl lt
    rw [← cells_eq s j] at cl
    have ne' : (endValue j (t i)).re ≠ 0 := by
      intro hz
      apply ne
      rw [←end_real,hz,ofReal_zero]
    have eq : sample (exp (-((p i).η:ℂ))) (Fused.familyA t i) j.val =
        (endValue j (t i)).re := by
      change sample (p i).q _ _ = _
      rw [(joined i).q_eq]
      rfl
    rw [←eq] at ne'
    have cmp := (hδ hi lt cl ne').oriented
    rw [eq] at cmp
    exact direction (p i) (t i) j cmp

theorem radiusBound_of_continuation (h : ∀ n : ℕ, 2 ≤ n → Continuation n) :
    RadiusBound :=
  radiusBound_of_rows (fun n _ => separates_all n) (fun n hn _ hb => (h n hn).rows (by omega) hb)

end XXZ.Arithmetic.Exterior
end

