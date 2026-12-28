import XXZ.PhaseFourSiteLightAuxiliary
import XXZ.PhaseFourSiteLightSlope

/-! The single-entry upper estimates are tested against rational
strict upper bounds. This gives open conditions also for varying
anisotropy. The real argument a in this module is measured in radians. -/
noncomputable section
open Real Filter Finset
open scoped Topology
namespace XXZ.Step70.Fusion.Band.Single
variable {M : ℕ} {b : Bool} {a x s B q : ℝ} {u : ℂ}

def shift (M : ℕ) (b : Bool) (a : ℝ) (u : ℂ) := 2*u.im + M*a - base b
def rate (M : ℕ) (b : Bool) (B a : ℝ) (u : ℂ) :=
  upper M b B a (2*u.re) (shift M b a u)

structure Ready (M : ℕ) (b : Bool) (B a : ℝ) (u : ℂ) : Prop where
  off : u.re ≠ 0
  positive : Positive M b a
  bound : ∀ k ≤ M, |direction M b a k| < B
  small : |cos a - cos (shift M b a u)| * B < 1/2
  pos : 0 < rate M b B a u

def Admissible (a : ℝ) (M : ℕ) (q : ℚ) (u : ℂ) : Prop :=
  ∃ b B, Ready M b B a u ∧ rate M b B a u/2 < q

theorem continuous_rate (M : ℕ) (b : Bool) (B : ℝ) :
    Continuous (fun p : ℝ × ℂ => rate M b B p.1 p.2) := by
  unfold rate upper center shift slope diag angle
  fun_prop

theorem Ready.near (h : Ready M b B a u) :
    ∀ᶠ p : ℝ × ℂ in 𝓝 (a,u), Ready M b B p.1 p.2 := by
  have hp : ContinuousAt (fun p : ℝ × ℂ => p.1) (a,u) := continuous_fst.continuousAt
  have ht : ContinuousAt (fun p : ℝ × ℂ => p.2.re) (a,u) :=
    (Complex.continuous_re.comp continuous_snd).continuousAt
  have hs : ContinuousAt (fun p : ℝ × ℂ => |cos p.1-cos (shift M b p.1 p.2)| * B) (a,u) := by
    unfold shift;fun_prop
  have hd : ∀ᶠ p : ℝ × ℂ in 𝓝 (a,u), ∀ k ∈ range (M+1), |direction M b p.1 k| < B := by
    refine (range (M+1)).eventually_all.mpr ?_
    intro k hk
    have hk' := Nat.lt_succ_iff.mp (mem_range.mp hk)
    exact hp.eventually ((direction_near h.positive hk').abs.eventually (gt_mem_nhds (h.bound k hk')))
  filter_upwards [ht.eventually_ne h.off,hp.eventually (positive_near h.positive),hd,
      hs.eventually (gt_mem_nhds h.small),
      ((continuous_rate M b B).continuousAt (x:=(a,u))).eventually (lt_mem_nhds h.pos)] with p h₀ h₁ h₂ h₃ h₄
  exact ⟨h₀,h₁,fun k hk => h₂ k (mem_range.mpr (by omega)),h₃,h₄⟩

theorem Ready.weight (h : Ready M b B a u) (k : Fin (M+1)) :
    0 < Single.weight M b a (shift M b a u) k :=
  weight_pos h.positive (fun i hi => (h.bound i hi).le) h.small.le k

theorem continuous_weight_aux (f g h : ℝ → ℝ) (s : ℝ × ℂ → ℝ) (p : ℝ × ℂ)
    (hf : ContinuousAt f p.1) (hg : ContinuousAt g p.1)
    (hh : ContinuousAt h p.1) (hs : ContinuousAt s p) :
    ContinuousAt (fun q : ℝ × ℂ => f q.1 * (1 + (h q.1 - s q)*g q.1)) p := by
  have hp : ContinuousAt (fun q : ℝ × ℂ => q.1) p := continuous_fst.continuousAt
  exact (hf.comp hp).mul (continuousAt_const.add (((hh.comp hp).sub hs).mul (hg.comp hp)))

theorem Ready.continuous_weight (h : Ready M b B a u) (k : Fin (M+1)) :
    ContinuousAt (fun p : ℝ × ℂ => Single.weight M b p.1 (shift M b p.1 p.2) k) (a,u) := by
  have hk : k.val≤M := by omega
  have hs : ContinuousAt (fun q : ℝ × ℂ => cos (shift M b q.1 q.2)) (a,u) := by
    unfold shift;fun_prop
  exact continuous_weight_aux (fun z => density M b z k.val) (fun z => direction M b z k.val)
    cos (fun q => cos (shift M b q.1 q.2)) (a,u) (density_cont h.positive hk)
    (direction_near h.positive hk) continuous_cos.continuousAt hs

theorem Ready.estimate (h : Ready M b B a u) (hq : rate M b B a u/2 < q) :
    ∃ r : ℝ, 0 < r ∧ r < q ∧ ∀ᶠ p : ℝ × ℂ in 𝓝 (a,u),
      Ready M b B p.1 p.2 ∧ rate M b B p.1 p.2 / 2 < r := by
  obtain ⟨r,hr,hr'⟩ := exists_between hq
  have hv : ContinuousAt (fun p : ℝ × ℂ => rate M b B p.1 p.2 / 2) (a,u) := ((continuous_rate M b B).div_const 2).continuousAt
  exact ⟨r,(half_pos h.pos).trans hr,hr',h.near.and (hv.eventually (gt_mem_nhds hr))⟩

def left (M : ℕ) (b : Bool) (a x t : ℝ) : ℂ :=
  ((x:ℂ) + (((base b+t:ℝ):ℂ))*Complex.I - ((M:ℂ)+1)*(a*Complex.I))/2

theorem left_shift (M : ℕ) (b : Bool) (a x t : ℝ) :
    shift M b a (left M b a x t) = t-a := by
  simp [shift,left]
  ring

theorem left_rate (M : ℕ) (b : Bool) (B a x t : ℝ) :
    rate M b B a (left M b a x t) = upper M b B a x (t-a) := by
  simp [rate,left_shift,show 2*(left M b a x t).re=x by simp [left];ring]

theorem ready_center (h : Positive M b a) (hx : x ≠ 0) :
    ∃ B : ℝ, ∀ᶠ t in 𝓝 0, Ready M b B a (left M b a x t) := by
  obtain ⟨B,_,he⟩ := common_bound h
  have h₀ : Ready M b (B+1) a (left M b a x 0) := by
    refine ⟨by simp [left,hx],h,fun k hk => (he.self_of_nhds.2 k hk).trans_lt (lt_add_one B),?_,?_⟩
    · simp [left_shift]
    rw [left_rate,upper_zero]
    exact center_pos M b a hx
  have ht : ContinuousAt (fun t => (a,left M b a x t)) 0 := by unfold left;fun_prop
  exact ⟨B+1,ht.eventually h₀.near⟩

end XXZ.Step70.Fusion.Band.Single
end




