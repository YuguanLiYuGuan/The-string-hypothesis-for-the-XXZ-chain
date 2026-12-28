import XXZ.PhaseFourSiteStripProbe
import XXZ.PhaseFourSiteLightTarget

/-! Step 69 §7. The actual one-site matrix fits the partial
trace calculation, including the two ends of the auxiliary index. -/
noncomputable section
open Complex Matrix Finset
open scoped Real Topology
namespace XXZ.Step61.Site.Fusion.Spin.Pass
open MetricForm.Line Step70.Fusion.Band
variable {M n : ℕ} {b : Bool} {B a : ℝ} {u : ℂ}

theorem gate_of_block (M : ℕ) (η u : ℂ) (a b : Bool) :
    block M η u a b = Weight.gate M (S η u) (p η) a b := by
  ext j k
  cases a <;> cases b
  · simp [block,Weight.gate,L,depth,opposite,Prod.ext_iff]
    split <;> simp_all
  · simp only [block,Weight.gate,Matrix.of_apply,L,depth,opposite,Prod.ext_iff,
      Bool.false_eq_true,ite_false,and_false,and_true,
      mul_zero,zero_add]
    by_cases h : j.val=0
    · simp [h,p_zero]
    by_cases h' : j.val=k.val+1
    · simp [h']
    simp [h',Fin.ext_iff,show j.val-1≠k.val by omega]
  · simp only [block,Weight.gate,Matrix.of_apply,L,depth,opposite,Prod.ext_iff,
      Bool.true_eq_false,ite_true,ite_false,and_false,
      and_true,mul_zero,zero_add]
    by_cases h : j.val=M
    · simp [h,p_zero,show M+1≠k.val by omega]
    simp only [Fin.ext_iff,min_eq_left (by omega : j.val+1≤M)]
    by_cases h' : j.val+1=k.val
    · simp [h',show M-j.val=M+1-k.val by omega]
    simp [h']
  · simp [block,Weight.gate,L,depth,opposite,Prod.ext_iff,show M-(M-j.val)=j.val by omega]
    split <;> simp_all

theorem gate_diag (M k : ℕ) (hk : k≤M) (b : Bool) (a : ℝ) (u : ℂ) :
    ‖S (anisotropy a) u (M-k)‖^2 + ‖S (anisotropy a) u k‖^2 =
      Single.diagonal M b a (2*u.re) (Single.shift M b a u) k := by
  unfold S
  refine Single.diag_pair _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
  all_goals simp [Single.angle,Single.shift,anisotropy,Nat.cast_sub hk]
  all_goals ring

theorem gate_flip (a : ℝ) (k : ℕ) : ‖p (anisotropy a) k‖^2 = Real.sin (k*a)^2 := by
  rw [p_value,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs]

def load (M : ℕ) (b : Bool) (a : ℝ) (u : ℂ) :=
  Single.weight M b a (Single.shift M b a u)

theorem single_mass (h : Single.Ready M b B a u) (n : ℕ) (k : Fin (M+1)) :
    Weight.mass (load M b a u) (single (n:=n) M (anisotropy a) u) k ≤
      Single.rate M b B a u ^ n * load M b a u k := by
  refine Weight.bound _ (fun n => single (n:=n) M (anisotropy a) u)
    (Weight.sparse M (S (anisotropy a) u) (p (anisotropy a))) ?_ ?_ h.pos.le ?_ n k
  · simp [single]
  · intro n x y a' b'
    rw [single_cons,gate_of_block]
  exact Single.weighted (fun k hk => gate_diag M k hk b a u) (gate_flip a)
    h.positive (fun k hk => (h.bound k hk).le) h.small.le

theorem single_row (h : Single.Ready M b B a u) (p : Equiv.Perm (Fin n)) (i j : Fin (M+1)) :
    square (row M (anisotropy a) u p i j) ≤
      Single.rate M b B a u ^ n * (load M b a u j / load M b a u i) := by
  refine le_trans (le_of_eq ?_) (Weight.entry h.weight _ i j (single_mass h n j))
  unfold square
  refine Fintype.sum_equiv (words p) _ _ fun x => Fintype.sum_equiv (words p) _ _ fun y => ?_
  rw [row_entry]
  rfl

end XXZ.Step61.Site.Fusion.Spin.Pass
end

/-! Constants from the two ends of a row are independent of
the physical length. Bound each pair before summing over the
auxiliary indices. -/
noncomputable section
open Complex Matrix Finset Filter
open scoped Real Topology
namespace XXZ.Step61.Site.Fusion.Spin.Pass
open MetricForm.Line Step70.Fusion.Band Step33 Step37
variable {M n : ℕ} {b : Bool} {B a : ℝ} {u : ℂ}

def ratio (M : ℕ) (b : Bool) (a : ℝ) (u : ℂ) (i j : Fin (M+1)) :=
  max (load M b a u i / load M b a u j) (load M b a u j / load M b a u i)

def cost (M : ℕ) (b : Bool) (a : ℝ) (u : ℂ) :=
  ∑ i : Fin (M+1), ∑ j : Fin (M+1),
    ‖boundary (anisotropy a) u i j‖ * ratio M b a u i j

theorem cost_nonneg (h : Single.Ready M b B a u) : 0≤cost M b a u :=
  sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (norm_nonneg _) ((div_nonneg (h.weight i).le (h.weight j).le).trans (le_max_left _ _))

theorem row_estimate (h : Single.Ready M b B a u) {U : FcMat n} (ho : U*Uᴴ=1) :
    (∑ r, ‖(Uᴴ * Step61.Site.Fusion.transfer n M (anisotropy a) u * U) r r‖) ≤
      cost M b a u * Single.rate M b B a u^(2*n) := by
  have he : restrict n (chain (2*n) M (anisotropy a) u) = Step61.Site.Fusion.transfer n M (anisotropy a) u := by
    ext i j
    exact chain_entry _ _ _ i j
  rw [←he]
  change total U _ ≤ _
  rw [chain,cost]
  refine total_sum U _ _ fun i => total_sum U _ _ fun j => ?_
  rw [total_scalar,mul_assoc]
  refine mul_le_mul_of_nonneg_left (physical_trace ho (sector_embedding n) ?_ ?_) (norm_nonneg _)
  · rw [mul_comm (ratio _ _ _ _ _ _)]
    exact (single_row h Fin.revPerm i j).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (pow_nonneg h.pos.le _))
  rw [mul_comm (ratio _ _ _ _ _ _)]
  exact (single_row h 1 j i).trans
    (mul_le_mul_of_nonneg_left (le_max_left _ _) (pow_nonneg h.pos.le _))

theorem cost_continuous (h : Single.Ready M b B a u) :
    ContinuousAt (fun t : ℝ × ℂ => cost M b t.1 t.2) (a,u) := by
  let η := fun t : ℝ × ℂ => anisotropy t.1
  have hη : Continuous η := by unfold η anisotropy;fun_prop
  have hw (i j : Fin (M+1)) :
      ContinuousAt (fun t : ℝ × ℂ => boundary (η t) t.2 i j) (a,u) := by
    have ho (k : ℕ) : cshift (η (a,u)) u k ≠ 0 :=
      in_domain (show (η (a,u)).re=0 by simp [η,anisotropy]) h.off k
    have hc (k : ℕ) : ContinuousAt (fun t : ℝ × ℂ => cshift (η t) t.2 k) (a,u) := by
      unfold cshift shift;fun_prop
    have hd (l k : ℕ) : ContinuousAt (fun t : ℝ × ℂ =>
        cshift (η t) t.2 l / cshift (η t) t.2 k) (a,u) :=
      (hc l).div (hc k) (ho k)
    have hf : ContinuousAt (fun t : ℝ × ℂ => sinh (2*t.2+M*η t)) (a,u) := by fun_prop
    have hg : ContinuousAt (fun t : ℝ × ℂ => 2*cosh t.2*cshift (η t) t.2 M) (a,u) :=
      (continuousAt_const.mul (continuous_cosh.comp continuous_snd).continuousAt).mul (hc M)
    have hl : ContinuousAt (fun t : ℝ × ℂ => leftD (cshift (η t) t.2) M j.val) (a,u) :=
      tendsto_finsetProd (range j.val) fun l _ => hd l (M-1-l)
    have hr : ContinuousAt (fun t : ℝ × ℂ => rightD (cshift (η t) t.2) M i.val) (a,u) :=
      tendsto_finsetProd (range i.val) fun k _ => hd (M-k) (k+1)
    exact (hf.div hg (mul_ne_zero (mul_ne_zero two_ne_zero (cosh_off h.off)) (ho M))).mul (hl.mul hr)
  have hr (i j : Fin (M+1)) : ContinuousAt
      (fun t : ℝ × ℂ => load M b t.1 t.2 i / load M b t.1 t.2 j) (a,u) :=
    (h.continuous_weight i).div (h.continuous_weight j) (h.weight j).ne'
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    (hw i j).norm.mul ((hr i j).sup (hr j i))

end XXZ.Step61.Site.Fusion.Spin.Pass
end

/-! Step 68 (3) and step 69 §7. Sum over the actual basis,
before any restriction to typical columns. -/
noncomputable section
open Complex Matrix Finset Filter
open scoped Real Topology
namespace XXZ.Step61.Site.Fusion.Spin.Pass
open MetricForm.Line Step70.Fusion Step70.Fusion.Band Step33 Step37 Step65.Ray Step65.Station
variable {M n : ℕ} {b : Bool} {B a : ℝ} {u : ℂ}

theorem diagonal_single (d : Step65.Physical.Data n a) (M : ℕ) (u : ℂ) (r : Word n) :
    ((along d.H (atAngle a))ᴴ * Step61.Site.Fusion.transfer n M (atAngle a) u * along d.H (atAngle a)) r r =
      probe d r M u := by
  rw [orthogonal,Matrix.mul_assoc]
  rfl

theorem solo (h : Single.Ready M b B (π*a) u) (d : Step65.Physical.Data n a) :
    (∑ r, ‖probe d r M u‖) ≤
      cost M b (π*a) u * Single.rate M b B (π*a) u^(2*n) := by
  have ho : along d.H (atAngle a) * (along d.H (atAngle a))ᴴ = 1 := by
    rw [orthogonal]
    exact mul_eq_one_comm.mp (Step65.Station.physical d.frame (parameter a).symm)
  simp_rw [←diagonal_single d]
  exact row_estimate h ho

theorem local_single {q : ℚ} (h : Single.Admissible (π*a) M q u) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 ≤ r ∧ r < q ∧ ∀ᶠ p : ℝ × ℂ in 𝓝 (a,u),
      p.2.re ≠ 0 ∧ ∀ n (d : Step65.Physical.Data n p.1),
      (∑ l, ‖probe d l M p.2‖) ≤ C * r^(2*n) * 2^(2*n) := by
  obtain ⟨b,B,h₀,h₁⟩ := h
  obtain ⟨r,hr,hr',he⟩ := h₀.estimate h₁
  let C := cost M b (π*a) u + 1
  have hC : 0≤C := add_nonneg (cost_nonneg h₀) one_pos.le
  have hh := (cost_continuous h₀).eventually (gt_mem_nhds (lt_add_one (cost M b (π*a) u)))
  have hp : Tendsto (fun p : ℝ × ℂ => (π*p.1,p.2)) (𝓝 (a,u)) (𝓝 (π*a,u)) := by
    exact (show Continuous (fun p : ℝ × ℂ => (π*p.1,p.2)) by fun_prop).tendsto _
  refine ⟨C,r,hC,hr.le,hr',?_⟩
  filter_upwards [hp.eventually (hh.and he)] with p hp'
  obtain ⟨hc,hp'',hb⟩ := hp'
  refine ⟨hp''.off,fun n d => (solo hp'' d).trans ?_⟩
  rw [mul_assoc C,←mul_pow]
  exact mul_le_mul hc.le (pow_le_pow_left₀ hp''.pos.le
    ((div_lt_iff₀ (by norm_num : (0:ℝ)<2)).mp hb).le _) (pow_nonneg hp''.pos.le _) hC

end XXZ.Step61.Site.Fusion.Spin.Pass
end


