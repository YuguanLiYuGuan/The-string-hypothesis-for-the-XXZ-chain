import XXZ.PhaseFourSiteJacSample
import XXZ.PhaseFourDetFixedSpecies

/-! Step 70, §4.1. For a fixed finite set of rows, the poles in
step 68, (7), stay uniformly separated as the angle tends to an
irrational limit. Factors whose order is zero cancel identically. -/
noncomputable section
open Set Filter Real
open scoped Topology Classical
namespace XXZ.Step70.Smooth
open Angles Angles.Contour Angles.Contour.Extension Step65.Ray Step68.Selected
variable {α : ℝ}

theorem phase_at (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α) (j : ℕ) :
    ((ordinaryRow α j).phase:ℂ)*Complex.I =
      (π:ℂ)*(atRow hα hi j).m*Complex.I := by
  unfold ordinaryRow
  dsimp only
  rw [←(atRow_data hα hi j).2.1]
  push_cast
  rfl

def species (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α) (k : ℕ) (a : ℝ) :
    Species (Fin k) where
  η := atAngle a
  length i := (ordinaryRow α i).len
  phase i := (ordinaryRow α i).phase*Complex.I
  imaginary := Step65.Ray.pure a
  pure _ := by simp
  parity i := by
    rw [phase_at hα hi, show (2:ℂ)*(π*(atRow hα hi i).m*Complex.I)=
      (atRow hα hi i).m*(2*π*Complex.I) by ring, Complex.exp_int_mul_two_pi_mul_I]

theorem order_nat {S : Type} (v : Species S) (a : v.Term) :
    ∃ m : ℕ, v.m a = (m:ℂ) := by
  have ht := a.2.1.isLt
  have he : 2*a.2.1.val+2 ≤ v.length a.1.1 + v.length a.1.2 := by omega
  cases h : a.2.2.2
  · refine ⟨v.length a.1.1 + v.length a.1.2 - (2*a.2.1.val+2),?_⟩
    simp only [Species.m,Step68.Selected.order,h,Bool.false_eq_true,ite_false,Nat.cast_sub he]
    push_cast
    ring
  refine ⟨v.length a.1.1 + v.length a.1.2 - 2*a.2.1.val,?_⟩
  simp only [Species.m,Step68.Selected.order,h,ite_true,Nat.cast_sub
    (show 2*a.2.1.val ≤ v.length a.1.1 + v.length a.1.2 by omega)]
  push_cast
  ring

theorem order_zero (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α) {S : Type}
    (v : Species S) (hv : v.η = atAngle α) (a : v.Term) (e : Bool)
    (hz : Complex.exp (-(v.θ a e))=1) : v.m a = 0 := by
  have h := v.θ_pair a
  have hp : Complex.exp (-(v.θ a true))=1 ∧ Complex.exp (-(v.θ a false))=1 := by
    cases e
    · rw [hz,mul_one] at h
      exact ⟨h,hz⟩
    rw [hz,one_mul] at h
    exact ⟨hz,h⟩
  obtain ⟨m,hm⟩ := order_nat v a
  rcases m.eq_zero_or_pos with h₀|h₀
  · rw [hm,h₀,Nat.cast_zero]
  exfalso
  apply (pivots m hα hi).nonzero m h₀ le_rfl
  rw [←hv,←hm,Complex.sinh]
  have hh : Complex.exp (v.m a*v.η) = Complex.exp (-(v.m a*v.η)) := by
    apply mul_left_cancel₀ (Complex.exp_ne_zero (-(v.phase a.1.1+v.σ a*v.phase a.1.2)))
    rw [←Complex.exp_add,←Complex.exp_add]
    convert hp.1.trans hp.2.symm using 2 <;> simp only [Species.θ,ite_true,
      Bool.false_eq_true,ite_false] <;> ring_nf
  rw [hh,sub_self,zero_div]

variable {hα : α ∈ Ioo (0:ℝ) 1} {hi : Irrational α}

theorem shift_continuous (k : ℕ) (a : (species hα hi k α).Term) (e : Bool) :
    ContinuousAt (fun x => Complex.exp (-safe ((species hα hi k x).θ a e))) α := by
  let v := species hα hi k α
  let g := fun x : ℝ => v.phase a.1.1 + v.σ a * v.phase a.1.2 +
    (if e then -v.m a else v.m a) * atAngle x
  change ContinuousAt (fun x => Complex.exp (-safe (g x))) α
  by_cases h : Complex.exp (-(g α)) = 1
  · have ht := order_zero hα hi v rfl a e h
    simp only [g,ht,neg_zero,ite_self,zero_mul,add_zero]
    exact continuousAt_const
  have hc : ContinuousAt (fun x => Complex.exp (-(g x))) α := by
    unfold g atAngle
    fun_prop
  refine hc.congr ?_
  filter_upwards [hc.eventually_ne h] with x hx
  simp [safe,hx]

theorem shifts (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α)
    {β : ℕ → ℝ} (hβ : Tendsto β atTop (𝓝 α)) (k : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      ∀ (a : (species hα hi k α).Term) e,
        4*δ ≤ ‖Complex.exp (-safe ((species hα hi k (β n)).θ a e))-1‖ := by
  obtain ⟨δ,hδ,hh⟩ := (species hα hi k α).δ_exists
  refine ⟨δ/2,half_pos hδ,eventually_all.mpr fun a => eventually_all.mpr fun e => ?_⟩
  have ht := (((shift_continuous (hα:=hα) (hi:=hi) k a e).tendsto.comp hβ).sub_const 1).norm
  exact (ht.eventually (Ioi_mem_nhds (show 4*(δ/2) <
      ‖Complex.exp (-safe ((species hα hi k α).θ a e))-1‖ by linarith [hh a e]))).mono
    fun _ hn => (le_of_lt hn)

end XXZ.Step70.Smooth
end

/-! The compact interval for the exponential coordinates is chosen
before the number of marked centres. On this interval the mask sum
itself also bounds the diagonal correction. -/
noncomputable section
open Set Filter Real
open scoped Topology Classical
namespace XXZ.Step70.Smooth
open Step68.Selected Volume Volume.Series
variable {I T : Type} {d H K : ℝ} {N : ℕ} {S : Set ℂ}

def segment (H : ℝ) := (fun t : ℝ => (t:ℂ)) '' Icc 1 (exp H)

theorem compact (H : ℝ) : IsCompact (segment H) :=
  isCompact_Icc.image Complex.continuous_ofReal

theorem distance (b u y : ℂ) (hb : ‖b‖ ≤ 1)
    (hm : (b*u).im=0) (hy : y.re=0) (hu : ‖u‖ ≤ H)
    (hz : 4*d ≤ ‖Complex.exp (-y)-1‖) :
    ‖b * pole b y u‖ ≤ exp H ∧ ∀ c ∈ segment H, 2*d ≤ ‖pole b y u - c‖ := by
  refine ⟨by simpa using (separated b u y 0 hb hm hy hu hz).1,?_⟩
  rintro _ ⟨c,hc,rfl⟩
  have h₁ : (↑(exp (-(b*u).re)):ℂ)*Complex.exp (-y) = pole b y u := by
    have hh : ((b*u).re:ℂ)=b*u := by apply Complex.ext <;> simp [hm]
    rw [Complex.ofReal_exp,←Complex.exp_add,pole,Complex.ofReal_neg,hh,neg_add]
  have h₂ : ‖Complex.exp (-y)‖=1 := by rw [Complex.norm_exp,Complex.neg_re,hy,neg_zero,exp_zero]
  have h₃ := unit_distance h₂ (exp_pos (-(b*u).re)).le hc.1
  rw [h₁] at h₃
  linarith only [hz,h₃]

def sampled (v : Factors I I T N H d) (h : ∀ i, v.w i ≤ H) :
    Scatter I T (segment H) d (exp H) where
  w i := v.w i
  u := v.u
  b := v.b
  plus := v.plus
  minus := v.minus
  mask := v.mask
  indices := v.indices
  domain i := ⟨exp (v.w i),⟨one_le_exp_iff.mpr (v.lower i),exp_le_exp.mpr (h i)⟩,
    Complex.ofReal_exp _⟩
  bounded := v.bounded
  poles a ha j y hy := distance _ _ _ (v.real a ha j).1 (v.real a ha j).2
    (v.shift a ha j y hy).1 (v.centres j) (v.shift a ha j y hy).2

theorem scatter_entries (v : Scatter I T S d K) (hd : 0 < d) (i j : I) :
    ‖v.mat i j‖ ≤ v.indices.card * (2*(K/d)) := by
  rw [Scatter.mat,Matrix.sum_apply]
  have one (a : T) (ha : a ∈ v.indices) (y : ℂ)
      (hy : y ∈ ({v.plus a j,v.minus a j} : Set ℂ)) :
      pole (v.b a j) y (v.u j) ≠ Complex.exp (v.w i) ∧
      ‖v.b a j * pole (v.b a j) y (v.u j) / (pole (v.b a j) y (v.u j)-Complex.exp (v.w i))‖ ≤ K/d := by
    obtain ⟨hh,hp⟩ := v.poles a ha j y hy
    have hz := hp _ (v.domain i)
    have ht := le_trans (show d ≤ 2*d by linarith) hz
    refine ⟨sub_ne_zero.mp (norm_pos_iff.mp (hd.trans_le ht)),?_⟩
    rw [norm_div]
    exact div_le_div₀ ((norm_nonneg _).trans hh) hh hd ht
  apply (norm_sum_le _ _).trans
  refine le_trans (Finset.sum_le_sum (g:=fun _ => 2*(K/d)) fun a ha => ?_) ?_
  · rw [Matrix.of_apply,norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) (v.bounded a ha i)).trans
    have hp := one a ha (v.plus a j) (by simp)
    have hm := one a ha (v.minus a j) (by simp)
    rw [Series.derivative _ _ _ _ _ hp.1 hm.1,neg_mul,neg_div,two_mul]
    exact (norm_add_le _ _).trans (add_le_add (by rw [norm_neg];exact hp.2) hm.2)
  simp

end XXZ.Step70.Smooth
end

