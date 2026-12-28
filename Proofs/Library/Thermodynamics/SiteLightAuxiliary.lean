import XXZ.PhaseFourSiteLightWeights

/-! In the original auxiliary basis use a real weight for each
index. After multiplication by this weight both adjacent squared
amplitudes give the same link at that edge. -/
noncomputable section
open Real Filter Finset
open scoped Topology
namespace XXZ.Step70.Fusion.Band.Single
open Step61.Site.Fusion.Spin.Pass.Weight
variable {M k : ℕ} {b : Bool} {a x s B : ℝ}

def density (M : ℕ) (b : Bool) (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | j+1 => density M b a j * (link M b a (j+1)/sin ((j+1:ℝ)*a)^2)

theorem positive_sin (h : Positive M b a) (hk : k<M) : sin ((k+1:ℝ)*a) ≠ 0 := by
  have hi := h (k+1) (by omega) (by omega)
  simp only [link,Nat.cast_add,Nat.cast_one] at hi
  exact right_ne_zero_of_mul (left_ne_zero_of_mul hi.ne')

theorem density_pos (h : Positive M b a) (hk : k≤M) : 0<density M b a k := by
  induction k with
  | zero => exact one_pos
  | succ k ih =>
    rw [density]
    exact mul_pos (ih (by omega)) (div_pos (h _ (by omega) hk)
      (sq_pos_of_ne_zero (positive_sin h hk)))

theorem density_cont (h : Positive M b a) (hk : k≤M) :
    ContinuousAt (fun z => density M b z k) a := by
  induction k with
  | zero => exact continuousAt_const
  | succ k ih =>
    simp only [density]
    have hl : ContinuousAt (fun z => link M b z (k+1)) a := by unfold link;fun_prop
    have hs : ContinuousAt (fun z => sin ((k+1:ℝ)*z)^2) a := by fun_prop
    exact (ih (by omega)).mul (hl.div hs (pow_ne_zero 2 (positive_sin h hk)))

theorem density_ratio (h : Positive M b a) (hk : k<M) :
    density M b a (k+1)*sin ((k+1:ℝ)*a)^2 = density M b a k*link M b a (k+1) ∧
    density M b a k*sin ((M-k:ℕ)*a)^2 = density M b a (k+1)*link M b a (k+1) := by
  have he : link M b a (k+1)^2 = sin ((k+1:ℝ)*a)^2 * sin ((M-k:ℕ)*a)^2 := by
    rw [link,Nat.cast_add,Nat.cast_one,show (M:ℝ)+1-(k+1) = ((M-k:ℕ):ℝ) by
      rw [Nat.cast_sub hk.le];ring,mul_pow,mul_pow,show sign b^2=1 by cases b <;> simp [sign],
      one_mul]
  have hp := positive_sin h hk
  rw [density]
  constructor
  · field_simp
  rw [mul_assoc (density M b a k),div_mul_eq_mul_div,←pow_two,he,mul_div_cancel_left₀ _ (pow_ne_zero 2 hp)]

theorem one_step {S p : ℕ → ℂ}
    (hd : ∀ k ≤ M, ‖S (M-k)‖^2 + ‖S k‖^2 = diagonal M b a x s k)
    (hf : ∀ k, ‖p k‖^2 = sin (k*a)^2) (h : Positive M b a) (f : ℕ → ℝ) (k : Fin (M+1)) :
    (∑ u : Bool, ∑ v : Bool, ∑ j : Fin (M+1),
      (density M b a j.val * f j.val) * ‖gate M S p u v j k‖^2) =
        density M b a k.val * tri M b a x s f k.val := by
  rw [one_site S p (fun j => density M b a j * f j),hd _ (by omega),hf,hf]
  have hu :
      (if k.val<M then density M b a (k.val+1) * f (k.val+1) * sin ((k.val+1:ℕ)*a)^2 else 0) =
        density M b a k.val * link M b a (k.val+1)*f (k.val+1) := by
    split
    next hk =>
      rw [Nat.cast_add,Nat.cast_one,mul_right_comm,(density_ratio h hk).1]
    next hk => rw [show k.val=M by omega,link_last,mul_zero,zero_mul]
  have hl :
      (if 0<k.val then density M b a (k.val-1) * f (k.val-1) * sin ((M+1-k.val:ℕ)*a)^2 else 0) =
        density M b a k.val * link M b a k.val*f (k.val-1) := by
    split
    next hk =>
      have he := (density_ratio h (k:=k.val-1) (by omega)).2
      rw [show k.val-1+1=k.val by omega,show M-(k.val-1)=M+1-k.val by omega] at he
      rw [mul_right_comm,he]
    next hk => rw [show k.val=0 by omega,link_zero,mul_zero,zero_mul]
  rw [hu,hl,tri]
  ring

def weight (M : ℕ) (b : Bool) (a s : ℝ) (k : Fin (M+1)) :=
  density M b a k.val * trial M b a s k.val

theorem weight_pos (h : Positive M b a) (hb : ∀ k ≤ M, |direction M b a k| ≤ B)
    (hs : |cos a-cos s| * B ≤ 1/2) (k : Fin (M+1)) : 0<weight M b a s k :=
  mul_pos (density_pos h (by omega)) (lt_of_lt_of_le (by norm_num) (trial_lower (hb k.val (by omega)) hs))

theorem weighted {S p : ℕ → ℂ}
    (hd : ∀ k ≤ M, ‖S (M-k)‖^2 + ‖S k‖^2 = diagonal M b a x s k)
    (hf : ∀ k, ‖p k‖^2 = sin (k*a)^2) (h : Positive M b a)
    (hb : ∀ k ≤ M, |direction M b a k| ≤ B) (hs : |cos a-cos s| * B ≤ 1/2)
    (k : Fin (M+1)) :
    (∑ u : Bool, ∑ v : Bool, ∑ j : Fin (M+1),
      weight M b a s j * ‖gate M S p u v j k‖^2) ≤
        upper M b B a x s * weight M b a s k := by
  unfold weight
  rw [one_step hd hf h,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (trial_upper h (by omega) (hb k.val (by omega)) hs x)
    (density_pos h (by omega)).le

end XXZ.Step70.Fusion.Band.Single
end

