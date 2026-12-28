import XXZ.PhaseFourMinorScatter
import XXZ.PhaseFourDetFixedUniform

noncomputable section
open Matrix Finset Real
namespace XXZ.Step68.Selected
open Step70.Volume Step70.Volume.Series
variable {I J T : Type} {n N k r : ℕ} {d K H : ℝ}

/-! Partition the real variables into unit intervals. The vertical
concatenation of approximations has the sum of the ranks and the same
entrywise error. -/
theorem by_intervals {A : Matrix I J ℂ} (p : I → Fin N)
    (h : ∀ v : Fin N, Decomp (A.submatrix (fun i : {i // p i=v} => i.val) id) r 1 K H) :
    Decomp A (N*r) 1 K H := by
  choose U V hu hv he using h
  let W := of fun (i:I) (j:Fin N × Fin r) =>
    if h : p i=j.1 then U j.1 ⟨i,h⟩ j.2 else 0
  let Z := of fun (i:Fin N × Fin r) j => V i.1 i.2 j
  apply permute (by simp) W Z
  · rintro i ⟨v,j⟩
    simp only [W,of_apply]
    split_ifs with ht
    · exact hu v ⟨i,ht⟩ j
    simp
  · exact fun i j => hv i.1 i.2 j
  intro i j
  rw [Matrix.sub_apply,Matrix.mul_apply,Fintype.sum_prod_type,Fintype.sum_eq_single (p i)]
  · simpa only [Matrix.sub_apply,submatrix_apply,id_eq,Matrix.mul_apply,W,Z,of_apply,
      ↓reduceDIte] using he (p i) ⟨i,rfl⟩ j
  intro v hv'
  simp [W,Ne.symm hv']

def segment : Set ℂ := (fun x : ℝ => (x:ℂ)) '' Set.Icc 1 (exp 1)

theorem segment_compact : IsCompact segment :=
  isCompact_Icc.image Complex.continuous_ofReal

def covering (d : ℝ) (hd : 0 < d) := complexity segment d segment_compact hd

theorem segment_mem {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    Complex.exp (x:ℂ) ∈ segment := by
  refine ⟨exp x,⟨Real.one_le_exp_iff.mpr hx,Real.exp_le_exp.mpr hx'⟩,?_⟩
  exact Complex.ofReal_exp _

theorem unit_distance {z : ℂ} (hz : ‖z‖=1) {ρ c : ℝ} (hp : 0 ≤ ρ) (hc : 1 ≤ c) :
    ‖z-1‖ ≤ 2*‖(ρ:ℂ)*z-c‖ := by
  have h₀ := zero_le_one.trans hc
  have h₁ := abs_norm_sub_norm_le ((ρ:ℂ)*z) (c:ℂ)
  rw [norm_mul,hz,mul_one,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_nonneg hp,abs_of_nonneg h₀] at h₁
  calc
    _ ≤ c * ‖z-1‖ := le_mul_of_one_le_left (norm_nonneg _) hc
    _ = ‖(c:ℂ)*(z-1)‖ := by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h₀]
    _ = ‖((c:ℂ)-ρ)*z + ((ρ:ℂ)*z-c)‖ := by congr 1;ring
    _ ≤ _ := by
      apply (norm_add_le _ _).trans
      rw [norm_mul,hz,mul_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
        abs_sub_comm,two_mul]
      exact add_le_add h₁ le_rfl

theorem separated (b u y : ℂ) (v : ℕ) (hb : ‖b‖ ≤ 1)
    (hm : (b*u).im=0) (hy : y.re=0) (hu : ‖u‖ ≤ H)
    (hz : 4*d ≤ ‖Complex.exp (-y)-1‖) :
    ‖b * pole b (y+v) u‖ ≤ exp H ∧
    ∀ c ∈ segment, 2*d ≤ ‖pole b (y+v) u - c‖ := by
  constructor
  · rw [norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) hb).trans
    rw [pole,Complex.norm_exp,Real.exp_le_exp]
    have hh : ‖b*u‖ ≤ H := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hb).trans hu
    simp only [Complex.neg_re,Complex.add_re,Complex.natCast_re,hy]
    linarith only [(abs_le.mp ((Complex.abs_re_le_norm (b*u)).trans hh)).1,
      Nat.cast_nonneg (α:=ℝ) v]
  rintro _ ⟨c,hc,rfl⟩
  have h₁ : (↑(exp (-((b*u).re+v))):ℂ)*Complex.exp (-y) = pole b (y+v) u := by
    have hh : ((b*u).re:ℂ)=b*u := by
      apply Complex.ext <;> simp [hm]
    rw [Complex.ofReal_exp,←Complex.exp_add,pole]
    push_cast
    rw [hh]
    ring_nf
  have h₂ : ‖Complex.exp (-y)‖=1 := by rw [Complex.norm_exp,Complex.neg_re,hy,neg_zero,exp_zero]
  have h₃ := unit_distance h₂ (exp_pos (-((b*u).re+v))).le hc.1
  rw [h₁] at h₃
  linarith only [hz,h₃]

end XXZ.Step68.Selected

end

noncomputable section
open Matrix Finset Real
namespace XXZ.Step68.Selected
open Step70.Volume Step70.Volume.Series
variable {I J T : Type} {n N k r : ℕ} {d K H : ℝ}

/-! A term of the sum of logarithmic derivatives in (7). The two
shifts are imaginary. Identically constant factors can be deleted.
The row masks allow selecting a species without restricting the
set of possible centres of the other species. -/
structure Factors (I J T : Type) (N : ℕ) (H d : ℝ) where
  w : I → ℝ
  u : J → ℂ
  b : T → J → ℂ
  plus : T → J → ℂ
  minus : T → J → ℂ
  mask : T → I → ℂ
  indices : Finset T
  lower : ∀ i, 0 ≤ w i
  upper : ∀ i, w i < N
  centres : ∀ j, ‖u j‖ ≤ H
  bounded : ∀ a ∈ indices, ∀ i, ‖mask a i‖ ≤ 1
  real : ∀ a ∈ indices, ∀ j, ‖b a j‖ ≤ 1 ∧ (b a j*u j).im=0
  shift : ∀ a ∈ indices, ∀ j, ∀ y ∈ ({plus a j,minus a j} : Set ℂ),
    y.re=0 ∧ 4*d ≤ ‖Complex.exp (-y)-1‖

namespace Factors
variable (v : Factors I J T N H d)

def mat := ∑ a ∈ v.indices, of fun i j => v.mask a i *
  logDeriv (factor (v.w i) (v.b a j) (v.plus a j) (v.minus a j)) (v.u j)

def cell (i : I) : Fin N := ⟨⌊v.w i⌋₊,
  (Nat.floor_lt (v.lower i)).mpr (v.upper i)⟩

theorem unit (i : I) : 0 ≤ v.w i-(v.cell i).val ∧ v.w i-(v.cell i).val ≤ 1 :=
  ⟨sub_nonneg.mpr (Nat.floor_le (v.lower i)),by
    change v.w i - (⌊v.w i⌋₊:ℝ) ≤ 1
    linarith [Nat.lt_floor_add_one (v.w i)]⟩

theorem translate (w b t s : ℂ) (m : ℕ) :
    factor (w-m) b (t+m) (s+m)=factor w b t s := by
  funext u
  simp only [factor,Pi.div_apply,numerator]
  ring_nf

set_option maxHeartbeats 600000 in
theorem approximate (hd : 0 < d) (k : ℕ) :
    Decomp v.mat (N*(v.indices.card*(covering d hd*k))) 1 (exp H/d)
      (v.indices.card * (2 * ((1/2:ℝ)^k*(exp H/d)))) := by
  apply by_intervals v.cell
  intro t
  let I' := {i // v.cell i=t}
  let w' (i : I') : ℂ := v.w i.val-(t.val:ℂ)
  have hw (i : I') : Complex.exp (w' i) ∈ segment := by
    obtain ⟨h₁,h₂⟩ := v.unit i.val
    rw [i.property] at h₁ h₂
    simpa [w'] using segment_mem h₁ h₂
  let mask' (a:T) (i:I') := v.mask a i.val
  let plus' (a:T) (j:J) := v.plus a j + t.val
  let minus' (a:T) (j:J) := v.minus a j + t.val
  have hp (a) (ha : a ∈ v.indices) (j) (y : ℂ)
      (hy : y ∈ ({plus' a j,minus' a j} : Set ℂ)) :
      ‖v.b a j * pole (v.b a j) y (v.u j)‖ ≤ exp H ∧
        ∀ c ∈ segment, 2*d ≤ ‖pole (v.b a j) y (v.u j) - c‖ := by
    obtain ⟨hb,hb'⟩ := v.real a ha j
    rcases hy with rfl|hy
    · obtain ⟨hy,hz⟩ := v.shift a ha j (v.plus a j) (by simp)
      exact separated _ _ _ _ hb hb' hy (v.centres j) hz
    change y=minus' a j at hy
    rw [hy]
    obtain ⟨hy,hz⟩ := v.shift a ha j (v.minus a j) (by simp)
    exact separated _ _ _ _ hb hb' hy (v.centres j) hz
  have hh := (kernels segment_compact hd).choose_spec w' v.u v.b plus' minus' mask'
    v.indices (exp H) hw (fun a ha i => v.bounded a ha i.val) hp k
  convert hh using 1
  · ext i j : 1
    simp only [submatrix_apply,id_eq,mat,Matrix.sum_apply,of_apply,mask',w',plus',minus',translate]
  rfl

end Factors

end XXZ.Step68.Selected

end

noncomputable section
open Matrix Finset Real
namespace XXZ.Step68.Selected
open Step70.Volume Step70.Volume.Series
variable {I J T : Type} {n N k r : ℕ} {d K H : ℝ}

namespace Factors
variable {P B : ℝ} (v : Factors I J T N H d)

theorem number (h : 1 ≤ log n) (hp : 0 ≤ P) :
    (terms P n:ℝ) ≤ (P/log 2+1)*log n := by
  unfold terms
  refine (Nat.ceil_lt_add_one (div_nonneg (mul_nonneg hp (by linarith : 0 ≤ log n))
    (log_pos (by norm_num : (1:ℝ)<2)).le)).le.trans ?_
  rw [mul_div_right_comm,add_mul,one_mul]
  exact add_le_add le_rfl h

theorem factor_terms (hd : 0 < d) (hl : 1 ≤ log n) (hP : 0 ≤ P)
    (hN : N ≤ P*log n) (ht : (v.indices.card:ℝ) ≤ P)
    (hB : P^2*covering d hd*((2*P+3)/log 2+1) ≤ B^2) :
    ((N*(v.indices.card*(covering d hd*terms (2*P+3) n)):ℕ):ℝ) ≤ (log (poly B n))^2 := by
  have h := number hl (show 0 ≤ 2*P+3 by positivity)
  have h₁ : 0 ≤ log n := by linarith
  rw [poly,log_exp]
  push_cast
  calc
    _ ≤ P*log n * (P*(covering d hd * (((2*P+3)/log 2+1)*log n))) := by gcongr
    _ = P^2*covering d hd*((2*P+3)/log 2+1)*(log n)^2 := by ring
    _ ≤ _ := by rw [mul_pow];exact mul_le_mul_of_nonneg_right hB (sq_nonneg _)

theorem truncate (hd : 0 < d) (hn : 0 < (n:ℝ)) (hl : 1 ≤ log n)
    (hP : 0 ≤ P) (hN : N ≤ P*log n) (ht : (v.indices.card:ℝ) ≤ P)
    (hB : P^2*covering d hd*((2*P+3)/log 2+1) ≤ B^2)
    (hH : H ≤ P*log n) (hk : 16*(2*P/d) ≤ n) :
    ∃ r : ℕ, (r:ℝ) ≤ (log (poly B n))^2 ∧
      Decomp v.mat r 1 (exp H/d) (1/(16*(n:ℝ)^2*poly P n)) := by
  let k := terms (2*P+3) n
  have hP' : 0 < poly P n := exp_pos _
  have he : poly P n * exp H ≤ exp (2*P*log n) := by
    rw [poly,←exp_add,exp_le_exp]
    linarith
  have hk' : 16*(2*v.indices.card/d) ≤ n := le_trans (by gcongr) hk
  have h := trunc_error hn (by positivity) hk' (by positivity) he
  have ha := mul_le_mul_of_nonneg_right h (exp_pos H).le
  have hh : v.indices.card * (2 * ((1/2:ℝ)^k*(exp H/d))) ≤ 1/(16*n^2*poly P n) := by
    apply le_trans _ (le_trans ha _)
    · unfold k
      exact le_of_eq (by ring)
    exact le_of_eq (by field_simp)
  obtain ⟨U,V,hU,hV,he⟩ := v.approximate hd k
  exact ⟨_,v.factor_terms hd hl hP hN ht hB,U,V,hU,hV,he.weaken hh⟩

end Factors

end XXZ.Step68.Selected

end

noncomputable section
open Matrix Finset Real
namespace XXZ.Step68.Selected
open Step70.Volume Step70.Volume.Series
variable {I J T : Type} {n N k r : ℕ} {d K H : ℝ}

/-! A sufficient condition for the rank correction in (8), for
any number of retained roots. Neither the degree of R nor the chain
length must equal the size of this matrix. -/
theorem correction_of_factors {P B α τ ξ : ℝ}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (u : I → ℕ) (v : Factors I I T N H d)
    {A : Matrix (Fin r) (Fin r) ℂ}
    {X Y' : Matrix (Step70.Volume.Index u J) (Fin r) ℂ}
    {Y X' : Matrix (Fin r) (Step70.Volume.Index u J) ℂ}
    {L : I → ℂ} {D : Matrix I J ℂ} {Y₀ : Matrix (Mark u) (J ⊕ I) ℂ}
    (h : Entry A (poly B n*poly B n)) (hc : Change X Y' Y X' α)
    (ht : 0 < τ) (hx : 0 ≤ ξ) (hl : ∀ i, τ ≤ ‖L i‖) (hD : Entry D ξ)
    (hy : Entry Y₀ ξ) (ht' : triBound u J τ ξ ≤ poly P n)
    (he : Entry (blockTriangular u L D Y₀ + centreInsert u J v.mat-X*A*Y)
      (1/(16*(n:ℝ)^2*poly P n)))
    (hsize : Fintype.card (Step70.Volume.Index u J)=r)
    (hr : (r:ℝ) ≤ 2*n)
    (hd : 0 < d) (hn : 0 < (n:ℝ)) (hlog : 1 ≤ log n)
    (hP : 0 ≤ P) (hN : N ≤ P*log n) (hT : (v.indices.card:ℝ) ≤ P)
    (hB : P^2*covering d hd*((2*P+3)/log 2+1) ≤ B^2)
    (hH : H ≤ P*log n) (hk : 16*(2*P/d) ≤ n)
    (hw : r * (α*1) ≤ poly B n) (hz : r * ((exp H/d)*α) ≤ poly B n)
    (hf : r * ((r * (α*(2*poly P n)))*α) ≤ poly B n) : Correction (poly B n) A := by
  obtain ⟨s,hs,hg⟩ := v.truncate hd hn hlog hP hN hT hB hH hk
  have hp : 0 < poly P n := exp_pos _
  have hh : (Fintype.card (Fin r):ℝ) ≤ 2*n := by rw [Fintype.card_fin];exact hr
  refine correction_of_phases u h hc ht hx hl hD hy ht' he hg
    (by positivity) (by positivity) hsize ?_ hs hw hz hf
  have hh' := small_error hn hh hp (le_refl (1/(16*(n:ℝ)^2*poly P n))) le_rfl
  rwa [Fintype.card_fin] at hh'

end XXZ.Step68.Selected
