import XXZ.PhaseFourSiteStripFinite
import XXZ.PhaseFourSiteStripData

/-! Step65_station (3)–(5), Step70_fusion §2. Reconstruct the shifted
sum using only nonvanishing on the finite segment in question. -/
noncomputable section
open Complex Polynomial Finset Matrix
namespace XXZ.Step61.Site.Fusion
open Step33 Step37 Step37.FcWronskian Step60.Fusion
variable {n : ℕ} {η u : ℂ} {w : Index n → ℂ}

def sampleY (η u : ℂ) (w : Index n → ℂ) (k : ℕ) :=
  tanh (shift η u k) * s (shift η u k)^(2*n)/(q η u w k*q η u w (k+1))

theorem source_equation (hs : sinh η ≠ 0) (hu : u.re ≠ 0)
    (hw : site n (cosh η) w = X^(2*n)) :
    weight η u * (Q n w).eval (s (u+η/2)) * (Q n w).eval (s (u-η/2)) +
        (FcWronskian.T n w).eval (s (u+η/2)) * (Q n w).eval (s (u-η/2)) -
        (Q n w).eval (s (u+η/2)) * (FcWronskian.T n w).eval (s (u-η/2)) =
      2*sinh η*(tanh u*s u^(2*n)) := by
  have h₁ := sinh_off hu
  have h₂ := cosh_off hu
  have hd : s (u+η/2) - s (u-η/2) ≠ 0 := by
    rw [two_shifts];exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero h₁) h₂) hs
  have ht : weight η u * (1+s u) = s (u+η/2)-s (u-η/2) := by
    rw [cosh_shift,two_shifts,weight]
    field_simp
  rw [show 2*sinh η*(tanh u*s u^(2*n))=weight η u*(site n (cosh η) w).eval (s u) by
    rw [hw,eval_pow,eval_X,weight,tanh_eq_sinh_div_cosh];ring,
    site_eval_rapidity _ _ _ _ (sub_ne_zero.mp hd),mul_add,
    ←mul_assoc (weight η u) (1+s u),ht,←mul_div_assoc,mul_div_cancel_left₀ _ hd]
  ring

theorem sample_increment (hs : sinh η ≠ 0) (hi : η.re=0) (hu : u.re ≠ 0)
    (hw : site n (cosh η) w = X^(2*n)) (k : ℕ)
    (hl : q η u w k ≠ 0) (hr : q η u w (k+1) ≠ 0) :
    2*sinh η * sampleY η u w k =
      weight η (shift η u k) + (t η u w (k+1)/q η u w (k+1) - t η u w k/q η u w k) := by
  have he : weight η (shift η u k) * q η u w (k+1)*q η u w k +
      t η u w (k+1)*q η u w k-q η u w (k+1)*t η u w k =
      2*sinh η*(tanh (shift η u k)*s (shift η u k)^(2*n)) := by
    simp only [q,t,xi_succ]
    exact source_equation hs (shift_off hi hu k) hw
  rw [sampleY,←mul_div_assoc,←he]
  field_simp
  ring

theorem sample_sum (hs : sinh η ≠ 0) (hi : η.re=0) (hu : u.re ≠ 0)
    (hw : site n (cosh η) w = X^(2*n)) (j : ℕ)
    (hq : ∀ k ≤ j, q η u w k ≠ 0) :
    rhs η u w j / (2*sinh η) =
      q η u w 0 * q η u w j * ∑ k ∈ range j, sampleY η u w k := by
  have he : 2*sinh η * (∑ k ∈ range j, sampleY η u w k) =
      total η u j + (t η u w j/q η u w j - t η u w 0/q η u w 0) := by
    rw [Finset.mul_sum,total]
    have h := sum_congr (s₁:=range j) rfl fun k hk =>
      sample_increment hs hi hu hw k (hq k (mem_range.mp hk).le) (hq (k+1) (mem_range.mp hk))
    exact h.trans (by rw [sum_add_distrib,Finset.sum_range_sub (fun k => t η u w k/q η u w k)])
  rw [div_eq_iff (mul_ne_zero two_ne_zero hs),mul_assoc (q η u w 0 * q η u w j),mul_comm _ (2*sinh η),he,rhs]
  have h₁ := hq 0 (Nat.zero_le _)
  have h₂ := hq j le_rfl
  field_simp
  ring

end XXZ.Step61.Site.Fusion
end

/-! Fixed, finite ordered traces on the actual orthogonal columns.
The two products A and B start at neighboring spectral parameters.
The right endpoint is excluded from A and the left from B. -/
noncomputable section
open Complex Polynomial Matrix Finset
open scoped Real
namespace XXZ.Step70.Fusion
open Angles Step33 Step37 Step37.FcWronskian Step65.Ray Step61.Site
attribute [local instance] period
variable {n : ℕ} {a x : ℝ} {i j : ℤ}

def initial (x a t : ℝ) (i : ℤ) := ((x:ℂ)+t*I)/2+i*atAngle a

theorem initial_off (hx : x ≠ 0) (a t : ℝ) (i : ℤ) : (initial x a t i).re ≠ 0 := by
  simp [initial,atAngle,hx]

theorem initial_shift (x a t : ℝ) (i : ℤ) (k : ℕ) :
    initial x a t (i+k) = Step61.Site.Fusion.shift (atAngle a) (initial x a t i) k := by
  unfold initial Step61.Site.Fusion.shift
  push_cast
  ring

theorem left_coe (n : ℕ) (R : ℂ[X]) (x a t : ℝ) (i : ℤ) :
    (physical n R x a t).l i = R.eval (s (initial x a t i-atAngle a/2)) := by
  rw [physical_l,turn,←AddCircle.coe_zsmul,←AddCircle.coe_add,←AddCircle.coe_sub,
    single_coe,zsmul_eq_mul]
  unfold initial atAngle
  push_cast
  congr 2
  ring

theorem physical_h_coe (n : ℕ) (R : ℂ[X]) (x a t : ℝ) (i : ℤ) :
    (physical n R x a t).h i = tanh (initial x a t i)*s (initial x a t i)^(2*n) := by
  rw [physical_h,turn,←AddCircle.coe_zsmul,←AddCircle.coe_add,source_coe,zsmul_eq_mul]
  have he : ((x:ℂ)+((t+i*(2*π*a):ℝ):ℂ)*I)/2=initial x a t i := by
    unfold initial atAngle
    push_cast
    ring
  rw [he]

theorem physical_q (w : Index n → ℂ) (x a t : ℝ) (i : ℤ) (k : ℕ) :
    (physical n (Q n w) x a t).l (i+k) =
      Step61.Site.Fusion.q (atAngle a) (initial x a t i) w k := by
  rw [left_coe,initial_shift]
  rfl

theorem physical_Y (w : Index n → ℂ) (x a t : ℝ) (i : ℤ) (k : ℕ) :
    (physical n (Q n w) x a t).Y (i+k) =
      Step61.Site.Fusion.sampleY (atAngle a) (initial x a t i) w k := by
  rw [Data.Y,physical_h_coe,physical_next,show i+(k:ℤ)+1=i+((k+1:ℕ):ℤ) by omega,
    physical_q,physical_q,initial_shift]
  rfl

def probe (d : Step65.Physical.Data n a) (r : Word n) (M : ℕ) (u : ℂ) :=
  column d.H r (atAngle a) ⬝ᵥ (Step61.Site.Fusion.transfer n M (atAngle a) u *ᵥ
    column d.H r (atAngle a))

theorem probe_eval (d : Step65.Physical.Data n a) (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hi : Irrational a) (r : Word n) (M : ℕ) {u : ℂ} (hu : u.re ≠ 0) :
    probe d r M u =
      Step61.Site.Fusion.rhs (atAngle a) u (d.w r) (M+1)/(2*sinh (atAngle a)) := by
  have he : column d.H r (atAngle a) ⬝ᵥ column d.H r (atAngle a) = 1 :=
    Step65.Station.ortho (Step65.Station.physical d.frame (parameter a).symm) r
  rw [probe,Step61.Site.Fusion.actual_transfer d ha hi r hu,dotProduct_smul,he,
    smul_eq_mul,mul_one]

theorem probe_sum (d : Step65.Physical.Data n a) (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hi : Irrational a) (r : Word n) (M : ℕ) (hx : x ≠ 0) (t : ℝ) (i : ℤ)
    (hr : ∀ j ∈ Icc i (i+M), (physical n (Q n (d.w r)) x a t).Regular j) :
    probe d r M (initial x a t i) =
      (physical n (Q n (d.w r)) x a t).l i *
      (physical n (Q n (d.w r)) x a t).l (i+((M+1:ℕ):ℤ)) *
      ∑ k ∈ range (M+1), (physical n (Q n (d.w r)) x a t).Y (i+k) := by
  have hw : site n (cosh (atAngle a)) (d.w r) = X^(2*n) :=
    Step65.Det.EvalAt.homogeneous (d.coordinates r)
      ((Step65.Det.real_frame d.frame (parameter a).symm).2 r).ne
  have hu := initial_off hx a t i
  have hq (k : ℕ) (hk : k ≤ M+1) : Step61.Site.Fusion.q (atAngle a)
      (initial x a t i) (d.w r) k ≠ 0 := by
    rw [← physical_q]
    by_cases h : k ≤ M
    · exact (hr _ (by rw [mem_Icc];omega)).1
    have h' := (hr (i+M) (by rw [mem_Icc];omega)).2.1
    rwa [physical_next,show i+(M:ℤ)+1=i+k by omega] at h'
  rw [probe_eval d ha hi r M hu,Step61.Site.Fusion.sample_sum (pivots n ha hi).sinh_ne
    (Step65.Ray.pure a) hu hw (M+1) hq,← physical_q,← physical_q,Nat.cast_zero,add_zero]
  simp_rw [physical_Y]

theorem sum_inside (f : Data) (i : ℤ) (M : ℕ) :
    ∑ k ∈ range M, f.Y (i+1+k) = f.inside i (i+M+1) := by
  exact Finset.sum_bij' (fun k _ => i+1+(k:ℤ)) (fun j _ => (j-i-1).toNat)
    (by intro k hk;rw [mem_range] at hk;rw [mem_Ioo];omega)
    (by intro j hj;rw [mem_Ioo] at hj;rw [mem_range];omega)
    (fun _ _ => by omega) (by intro j hj;rw [mem_Ioo] at hj;omega)
    (fun _ _ => rfl)

theorem sum_endpoints (f : Data) (i : ℤ) (M : ℕ) :
    (∑ k ∈ range (M+1), f.Y (i+k)) = f.Y i + f.inside i (i+M+1) ∧
    (∑ k ∈ range (M+1), f.Y (i+1+k)) = f.inside i (i+M+1) + f.Y (i+M+1) := by
  constructor
  · rw [sum_range_succ',←sum_inside]
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,add_zero,add_comm (f.Y i)]
    congr 1
    exact sum_congr rfl fun k _ => by rw [show i+((k:ℤ)+1)=i+1+k by omega]
  · rw [sum_range_succ,←sum_inside,show i+1+(M:ℤ)=i+M+1 by omega]

theorem probe_pair (d : Step65.Physical.Data n a) (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hi : Irrational a) (r : Word n) (M : ℕ) (hx : x ≠ 0) (t : ℝ) (i : ℤ)
    (hr : ∀ j ∈ Icc i (i+M+1), (physical n (Q n (d.w r)) x a t).Regular j) :
    (physical n (Q n (d.w r)) x a t).A i (i+M+1) = probe d r M (initial x a t i) ∧
    (physical n (Q n (d.w r)) x a t).B i (i+M+1) = probe d r M (initial x a t (i+1)) := by
  obtain ⟨hl,hb⟩ := sum_endpoints (physical n (Q n (d.w r)) x a t) i M
  rw [probe_sum d ha hi r M hx t i (fun j hj => hr _ (by rw [mem_Icc] at hj ⊢;omega)),
    probe_sum d ha hi r M hx t (i+1) (fun j hj => hr _ (by rw [mem_Icc] at hj ⊢;omega)),hl,hb,
    show i+((M+1:ℕ):ℤ)=i+M+1 by omega,show i+1+((M+1:ℕ):ℤ)=i+M+1+1 by omega,
    Data.A,Data.B,physical_next,physical_next]
  exact ⟨rfl,rfl⟩

theorem probe_interior (d : Step65.Physical.Data n a) (ha : a ∈ Set.Ioo (0:ℝ) 1)
    (hi : Irrational a) (r : Word n) (M : ℕ) (hx : x ≠ 0) (t : ℝ) (i : ℤ)
    (hr : ∀ j ∈ Icc i (i+M+2), (physical n (Q n (d.w r)) x a t).Regular j) :
    (physical n (Q n (d.w r)) x a t).C i (i+M+2) = probe d r M (initial x a t (i+1)) := by
  rw [probe_sum d ha hi r M hx t (i+1) (fun j hj => hr _ (by rw [mem_Icc] at hj ⊢;omega)),
    sum_inside,show i+1+((M+1:ℕ):ℤ)=i+M+2 by omega,
    show i+((M+1:ℕ):ℤ)+1=i+M+2 by omega,Data.C,physical_next]

end XXZ.Step70.Fusion
end

