import XXZ.PhaseFourDetFixedInstalled

noncomputable section
open Polynomial Matrix Finset Real
namespace XXZ.Step68.Selected
open Step68.Shift Step70.Volume
variable {n M q b p a : ℕ} {l L K H : ℝ} {w : Window M q b p a}

open Step65.Orbits Step65.Orbits.Nodes Step61.Limit Step61.Orbit
  Step61.Site Step60.Fusion Filter
open Step65.Det hiding poly

theorem poly_budget {C B : ℝ} (hn : 2 ≤ (n:ℝ)) (hl : 1 ≤ log n)
    (hB : 48 ≤ B) (hC : 0 ≤ C) (hc : 2*C ≤ B) :
    2*n ≤ poly B n ∧ 1+2*Node.Fine.base n ≤ poly B n ∧
    exp (C*n*(1+log n)) ≤ (poly B n)^n := by
  have hp : 1 ≤ (n:ℝ) := by linarith
  have h₁ : 0 < (n:ℝ) := by linarith
  have h₂ : 0 ≤ log n := by linarith
  have hh : (n:ℝ)^48 ≤ poly B n := by
    unfold poly
    conv_lhs => rw [←exp_log h₁,←exp_nat_mul]
    apply exp_le_exp.mpr
    push_cast
    exact mul_le_mul_of_nonneg_right hB h₂
  refine ⟨?_,?_,?_⟩
  · exact (show 2*n ≤ (n:ℝ)^2 by nlinarith).trans
      ((pow_le_pow_right₀ hp (show 2 ≤ 48 by decide)).trans hh)
  · have h₀ : 1 ≤ (n:ℝ)^8 := one_le_pow₀ hp
    have h₃ : 200000000001 ≤ (n:ℝ)^40 :=
      (show (200000000001:ℝ) ≤ 2^40 by norm_num).trans
        (pow_le_pow_left₀ (by norm_num) hn 40)
    apply le_trans _ hh
    rw [show 48=40+8 by decide,pow_add,Node.Fine.base]
    linarith only [h₀,mul_le_mul_of_nonneg_right h₃ (pow_nonneg h₁.le 8)]
  unfold poly
  rw [←exp_nat_mul,exp_le_exp]
  have h₃ := mul_le_mul_of_nonneg_right hc h₂
  have h₄ := mul_le_mul_of_nonneg_left hl hC
  exact (show C*n*(1+log n)=n*(C*(1+log n)) by ring).trans_le
    (mul_le_mul_of_nonneg_left (by linarith) h₁.le)

def Actual (n m d : ℕ) (K : ℝ) : Prop :=
  ∃ O H A B τ, Homogeneous n m d O H A B τ ∧
    ∀ i, ∃ f : Frame, f.n=n ∧ f.m=m ∧ f.d=d ∧ f.A=A i ∧ f.B=B i ∧
      Controlled f K ∧ ∃ x : Point f.n, f.shape.Φ x=0 ∧ f.shape.pr x=f.chosen

theorem fixed_controlled {m d : ℕ} (hm : 2 ≤ m) (hd : d.Coprime m)
    (h₀ : 0 < d) (h₁ : d < m) :
    ∃ B₀ : ℝ, 2 ≤ B₀ ∧ ∀ B, B₀ ≤ B → ∀ᶠ n in atTop, Actual n m d (poly B n) := by
  obtain ⟨C,hC,h⟩ := fixed_actual hm hd h₀ h₁
  let a := ‖(Complex.sinh (angle d m))⁻¹‖
  let t := |log (angleFactor m d)|
  have ha : 0 ≤ a := norm_nonneg _
  have ht : 0 ≤ t := abs_nonneg _
  refine ⟨48+2*C+a+t,by linarith,fun B hB => ?_⟩
  have hr := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [h,hr.eventually (eventually_ge_atTop 2),
    (tendsto_log_atTop.comp hr).eventually (eventually_ge_atTop 1)]
    with n hn hn' hl
  have h₃ : 48 ≤ B := by linarith
  have h₄ : B ≤ log (poly B n) := by
    rw [poly,log_exp]
    exact le_mul_of_one_le_right (by linarith) hl
  have h₅ : B ≤ poly B n := h₄.trans (log_le_self (exp_pos _).le)
  obtain ⟨hcard,hbase,hbound⟩ := poly_budget hn' hl h₃ hC (show 2*C ≤ B by linarith)
  obtain ⟨O,H,A,B',τ,hh,hs⟩ := hn
  refine ⟨O,H,A,B',τ,hh,fun i => ?_⟩
  obtain ⟨f,hf,hm',hd',hA,hB',hb,hq,hJ,hI⟩ := hs i
  obtain ⟨x,hx,_,_,he⟩ := f.site_exists
  refine ⟨f,hf,hm',hd',hA,hB',?_,x,hx,he⟩
  have hp : 0 ≤ poly B n := (exp_pos _).le
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hf]
    exact_mod_cast (show 1 ≤ (n:ℝ) by linarith)
  · rw [hf];exact hcard
  · change ‖(Complex.sinh (angle f.d f.m))⁻¹‖ ≤ _
    rw [hm',hd']
    exact (show a ≤ B by linarith).trans h₅
  · rw [f.shape.factor_closed]
    change |log (angleFactor f.m f.d)| ≤ _
    rw [hm',hd']
    exact (show t ≤ B by linarith).trans h₄
  · intro u hu
    have hz := hb u hu
    rw [hf] at hz
    exact (add_le_add_right hz 1).trans hbase
  · rw [hf];exact fun i => (hq i).trans hbound
  rw [hf]
  exact mat_bound f (pow_nonneg hp n) (hJ.trans hbound)
    (fun v => (hI v).trans (mul_le_mul_of_nonneg_right hbound (norm_nonneg _)))

end XXZ.Step68.Selected

end

noncomputable section
open Polynomial Matrix Finset Real
namespace XXZ.Step68.Selected
open Step68.Shift Step70.Volume
variable {n M q b p a : ℕ} {l L K H : ℝ} {w : Window M q b p a}

/-! The discarded roots only cost b log n/n after normalization.
Keep the statement valid for subsequences chosen inside sectors. -/
open Filter Step65.Orbits.Nodes Step61.Limit
open scoped Topology

theorem error_zero (B : ℝ) {n b : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (hb : Tendsto (fun i => (b i:ℝ)*log (n i)/n i) atTop (𝓝 0)) :
    Tendsto (fun i => errorBound (n i) (b i) (poly B (n i))/(n i:ℝ)^2) atTop (𝓝 0) := by
  have h (k : ℕ) : Tendsto (fun i => log (n i:ℝ)^k / n i) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_pow_log_div_mul_add_atTop 1 0 k one_ne_zero).comp
      ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hn)
  have he := (((h 1).const_mul (22*B)).add ((h 3).const_mul (3510*B^3))).add
    (hb.const_mul (4691*B))
  simp only [mul_zero,add_zero,pow_one] at he
  apply he.congr'
  filter_upwards [hn.eventually (eventually_ge_atTop 1)] with i hi
  have hp : (n i:ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hi)
  simp only [errorBound,poly,log_exp]
  field_simp

theorem fixed_rate {f : ℕ → Frame} {q b p a : ℕ → ℕ} {l L : ℕ → ℝ} {B : ℝ}
    {w : ∀ i, Window (f i).M₀ (q i) (b i) (p i) (a i)}
    {x : ∀ i, Point (f i).n}
    (hn : Tendsto (fun i => (f i).n) atTop atTop)
    (hb : Tendsto (fun i => (b i:ℝ)*log (f i).n/(f i).n) atTop (𝓝 0))
    (hc : ∀ᶠ i in atTop, Controlled (f i) (poly B (f i).n))
    (hg : ∀ᶠ i in atTop, Placement (f i) (w i) (l i) (L i) (poly B (f i).n))
    (ha : ∀ᶠ i in atTop, Correction (poly B (f i).n) (pullback (f i) (w i)))
    (hx : ∀ᶠ i in atTop, (f i).shape.Φ (x i)=0 ∧ (f i).shape.pr (x i)=(f i).chosen) :
    Tendsto (fun i => (log ‖((f i).shape.dΦ (x i)).toLinearMap.det‖ -
      mainTerm (w i) (f i).n)/((f i).n:ℝ)^2) atTop (𝓝 0) := by
  apply squeeze_zero_norm' _ (error_zero B hn hb)
  filter_upwards [hc,hg,ha,hx] with i h g a x
  rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (sq_nonneg ((f i).n:ℝ))]
  exact div_le_div_of_nonneg_right (h.estimate g a x.1 x.2).2 (sq_nonneg _)

end XXZ.Step68.Selected

end

noncomputable section
open Polynomial Matrix Finset Real
namespace XXZ.Step68.Selected
open Step68.Shift Step70.Volume
variable {n M q b p a : ℕ} {l L K H : ℝ} {w : Window M q b p a}

/-! Without a lower bound on the phase derivatives the determinant
still has the upper bound in (8). Use only the second inequality of
the finite comparison. Its right side is independent of the correction. -/
section
variable {m N : Type} [Fintype m] [DecidableEq m] [Fintype N] [DecidableEq N] [Nonempty N]
  {U : Matrix N m ℂ} {V : Matrix m N ℂ}
  {S : Matrix m N ℂ} {T : Matrix N m ℂ}
  {J I : Matrix N N ℂ} {d : ℕ} {R P : ℝ}

set_option maxHeartbeats 600000 in
theorem upper_cost (hd : Fintype.card m+d=Fintype.card N)
    (hi : J*I = 1) (hs : S*U=1) (ht : V*T=1)
    (hn : 2 ≤ (Fintype.card N:ℝ)) (hR : (Fintype.card N:ℝ) ≤ R)
    (hK : (Fintype.card N:ℝ) ≤ K) (hP : 0 ≤ P)
    (hj : Entry J (R*R)) (hb : Entry I (R*R)) (hp : Entry S P) (hq : Entry T P)
    (ha : Entry (V*J*U) (K*K)) (hv : Entry V (K*R)) (hu : Entry U (K*R)) :
    log ‖J.det‖ + log (columns U) + log (rows V) ≤
      5*Fintype.card N*log K + 12*d*log R := by
  have hk : 1 ≤ K := by linarith
  have hr : 1 ≤ R := by linarith
  have hk' := zero_lt_one.trans_le hk
  have hr' := zero_lt_one.trans_le hr
  let f := fun _ : m => K
  have h₁ : Entry (1 : Matrix m m ℂ) 1 := by
    intro i j
    rw [Matrix.one_apply]
    split <;> simp
  have h₂ : Entry (V*J*U-1) (K*K+1) := by
    intro i j
    rw [Matrix.sub_apply]
    exact (norm_sub_le _ _).trans (add_le_add (ha i j) (h₁ i j))
  obtain ⟨hl,hh⟩ := comparison d hd J I U V S T (V*J*U-1) 1 1 hi hs ht
    (by simp) f f hr'.le hr hP (by positivity) hk'.le
    (fun _ => hk'.le) (fun _ => hk'.le) hj hb hp hq h₂
    (h₁.weaken (by nlinarith)) (h₁.weaken hk) ha hv hu
  obtain ⟨hc,_⟩ := log_charge m N m d hr' hP (show 0 ≤ K*K+1 by positivity) hk'
  have ht' := pos_of_mul_pos_left (zero_lt_one.trans_le hl) hc.le
  have hne := mul_ne_zero_iff.mp ht'.ne'
  have hx' := mul_ne_zero_iff.mp hne.1
  have h := log_le_log ht' hh
  rw [log_bound N d f f hr (fun _ => hk') (fun _ => hk'),log_mul hne.1 hne.2,
    log_mul hx'.1 hx'.2] at h
  have h₃ := bounded (Fin 0) N d f f hd (by simp) hn hR hK le_rfl le_rfl
    (le_refl R) hr'.le (fun _ => hk) (fun _ => hk)
  have h₄ := h.trans ((le_max_right _ _).trans h₃)
  simp only [f,sum_const,card_univ,nsmul_eq_mul,Fintype.card_fin,Nat.cast_zero,
    mul_zero,zero_mul,add_zero] at h₄
  have he : (Fintype.card m:ℝ) ≤ Fintype.card N :=
    Nat.cast_le.mpr (by omega)
  linarith only [h₄,mul_le_mul_of_nonneg_right he (log_nonneg hk)]

end

end XXZ.Step68.Selected

end

noncomputable section
open Polynomial Matrix Finset Real
namespace XXZ.Step68.Selected
open Step68.Shift Step70.Volume
variable {n M q b p a : ℕ} {l L K H : ℝ} {w : Window M q b p a}

theorem Data.comparison_upper (r : Data w n l L K)
    {J : Matrix (Fin (M+M)) (Fin (M+M)) ℂ} (hj : InverseBound J (K^n))
    (ha : Entry (output w n * J * w.sourceMatrix) (K*K)) :
    log ‖J.det‖ + log (columns w.sourceMatrix)+log (rows (output w n)) ≤
      10*n*log K+192*n*b*log K := by
  rcases Nat.eq_zero_or_pos M with hM|hM
  · have he := w.count
    have hq : q=0 := by omega
    subst M q
    have hk := log_nonneg r.strip.one
    have : IsEmpty (Fin (0+0)) := by rw [Nat.zero_add];infer_instance
    have : IsEmpty (Fin (2*0)) := by rw [Nat.mul_zero];infer_instance
    simp only [columns,rows,det_isEmpty,norm_one,Real.sqrt_one,log_one,add_zero]
    positivity
  let _ : Nonempty (Fin (M+M)) := ⟨⟨0,by omega⟩⟩
  let R := (K^n)^8
  have hd : Fintype.card (Fin (2*q)) + 2*b = Fintype.card (Fin (M+M)) := by
    simp only [Fintype.card_fin]
    have := w.count
    omega
  have hn : (M:ℝ) ≤ n := by exact_mod_cast r.dims
  have hn' : 2 ≤ (Fintype.card (Fin (M+M)):ℝ) := by
    rw [Fintype.card_fin]
    exact_mod_cast (show 2 ≤ M+M by omega)
  have hN : (Fintype.card (Fin (M+M)):ℝ) ≤ K := by
    rw [Fintype.card_fin,Nat.cast_add]
    linarith only [hn,r.card]
  have hk := r.strip.one
  have hx : K^n ≤ R := le_self_pow₀ r.size_one (by decide)
  have hh := r.base_power.trans hx
  have h₀ : 0 ≤ R := (zero_le_one.trans hk).trans hh
  have hJ : K^n ≤ R*R := hx.trans (le_mul_of_one_le_left h₀ (hk.trans hh))
  have hV : R ≤ K*R := le_mul_of_one_le_left h₀ hk
  have hU : (K^n)^7 ≤ K*R := (pow_le_pow_right₀ r.size_one (by decide : 7 ≤ 8)).trans hV
  obtain ⟨hJ₀,I,hi,hI₀⟩ := hj
  obtain ⟨hs,ht,hS,hT⟩ := r.inverses
  have h := upper_cost hd hi hs ht hn' (hN.trans hh) hN
    (pow_nonneg (zero_le_one.trans r.size_one) 195)
    (hJ₀.weaken hJ) (hI₀.weaken hJ) hS hT ha (r.target.weaken hV) (r.source.weaken hU)
  simp only [R,Fintype.card_fin,log_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at h
  linarith only [h,mul_le_mul_of_nonneg_right hn (log_nonneg hk)]

theorem Data.determinant_upper (r : Data w n l L K)
    {J : Matrix (Fin (M+M)) (Fin (M+M)) ℂ} (hj : InverseBound J (K^n))
    (ha : Entry (output w n * J * w.sourceMatrix) (K*K)) :
    log ‖J.det‖-mainTerm w n ≤ 20*n*log K + 203*n*b*log K := by
  obtain ⟨hs,ht,_,_⟩ := r.inverses
  have hv : rows (output w n) ≠ 0 := by
    have he : (back w n)ᴴ * (output w n)ᴴ=1 := by rw [←conjTranspose_mul,ht,conjTranspose_one]
    simpa only [columns,conjTranspose_conjTranspose,rows] using left_positive he
  have h := r.estimate (left_positive hs) hv
    (exp (-log (rows (output w n))-log (columns w.sourceMatrix)))
  rw [log_exp,sub_add_cancel,neg_add_cancel,abs_zero,abs_le] at h
  linarith only [h.2,r.comparison_upper hj ha]

open Step65.Orbits.Nodes Step61.Limit

theorem Controlled.upper {f : Frame} {w : Window f.M₀ q b p a}
    (h : Controlled f K) (g : Placement f w l L K)
    (ha : Entry (pullback f w) (K*K)) {x : Point f.n}
    (hx : f.shape.Φ x=0) (he : f.shape.pr x=f.chosen) :
    (f.shape.dΦ x).toLinearMap.det ≠ 0 ∧
    log ‖(f.shape.dΦ x).toLinearMap.det‖-mainTerm w f.n ≤
      22*f.n*log K+203*f.n*b*log K := by
  obtain ⟨hn,hl⟩ := h.lift hx he
  have hu := (h.data g).determinant_upper h.inverse ha
  exact ⟨hn,by linarith only [(abs_le.mp hl).2,hu]⟩

end XXZ.Step68.Selected
