import XXZ.PhaseFourSiteJacSpecies

/-! Assemble the marked rows for step 70, §4.1. The only lower
bound taken from the contour step is for a centre derivative after
an error bounded independently of n. -/
noncomputable section
open Real Filter Set
open scoped Topology Classical
namespace XXZ.Step70.Smooth
open Angles Angles.Potential Angles.Contour Angles.Contour.Extension Angles.Assignment
open Volume Step33 Step37.FcWronskian Step65.Ray Step68.Selected
variable {α a D R B E c l M L δ K : ℝ}
  {hα : α ∈ Ioo (0:ℝ) 1} {hi : Irrational α} {n q b p f k : ℕ}
  {Z : ℕ → Finset ℝ} {s : Step65.Physical.Data n a} {u : Word n}
  {w : Window n q b p f} {A : Arranged w (ordinaryRow α) k Z}
  {z : Member (ordinaryRow α) k Z → ℂ}

def totalLength (α : ℝ) (k : ℕ) := ∑ i : Fin k, (ordinaryRow α i).len

theorem length_bound (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α) (i : StringIndex k Z) :
    stringSize (ordinaryRow α) i = (atRow hα hi i.1).u ∧
    (atRow hα hi i.1).u ≤ totalLength α k := by
  have he : (atRow hα hi i.1).u = (ordinaryRow α i.1).len := (atRow_data hα hi i.1).1
  rw [he]
  exact ⟨rfl,Finset.single_le_sum (f:=fun j : Fin k => (ordinaryRow α j).len)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)⟩

theorem centre_lower {T : Type} {S : Set ℂ} {P : ℝ} (h : Actual s u A z)
    (r : w.Regular (l/4) M K) (hw : Witness hα hi s u l E c z)
    (hs : A.Shifted K) (hK : 10 ≤ K) (hc : 1 ≤ c*n)
    (he : assignmentError n/2 ≤ (K^34)⁻¹)
    (v : Scatter (StringIndex k Z) T S δ P) (hδ : 0 < δ)
    (hE : slopeCost (l/4) M (totalLength α k) + L + v.indices.card * (2*(P/δ)) ≤ E)
    (hL : ∀ i : StringIndex k Z, ‖logDeriv (fun y => (-1:ℂ) /
      quotient hα hi n (Q n (s.w u)) a z i y) i.2.val -
      Smooth.ideal A i (atRow hα hi i.1) a i.2.val‖ ≤ L) (i : StringIndex k Z) :
    K⁻¹ ≤ ‖A.slope n i - v.mat i i‖ := by
  have hu := length_bound hα hi i
  have ht := slope_of_close (x:=i.2.val) r.toStrip hs hK r.card h.angle
    (h.close hw.lifted) he i hu.1 hu.2 rfl (phase_at hα hi i.1)
  refine le_trans (inv_le_one_of_one_le₀ (by linarith : 1 ≤ K))
    (hc.trans (le_of_lt (hw.lower i _ ?_)))
  let y := logDeriv (fun y => (-1:ℂ) / quotient hα hi n (Q n (s.w u)) a z i y) i.2.val
  let x := Smooth.ideal A i (atRow hα hi i.1) a i.2.val
  rw [show A.slope n i-v.mat i i-y = ((A.slope n i-x)-(y-x))-v.mat i i by ring]
  exact (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add ht (hL i)))
    (scatter_entries v hδ i i)).trans hE)

theorem actual_weights (h : Actual s u A z) (r : w.Regular (l/4) M K)
    (hw : Witness hα hi s u l E c z) (hG : Global n a D R)
    (hd : ∀ j, ‖(Volume.denominator w.root j)⁻¹‖ ≤ exp (D*n))
    (he : 2*assignmentError n ≤ 1) :
    w.Weights (endpointWeight ∘ (arrangedLayout A).x) R := by
  have hx := h.endpoint hw.lifted hw.separated
  refine Window.weights_of_site r h.factor (hG.source s u) hG.large ?_ ?_
    (arrangedLayout A).x (fun i => (hx i).1) (fun i => (hx i).2.1)
      (fun i => (hx i).2.2) (fun i => (h.gap hw.lifted i).trans he) h.pair_real
  · rw [h.transfer]
    exact hG.transfer s u
  exact fun i => (hd i).trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hG.denom (Nat.cast_nonneg n)))

theorem actual_geometry (h : Actual s u A z) (r : w.Regular (l/4) M K)
    (hG : Global n a D R) (hB : Window.remainderCost (atAngle a) (l/4) M ≤ B) :
    w.Geometry (7*R) B := by
  refine r.geometry h.equations ((Window.physical_heights h.factor (hG.source s u)).1.trans ?_) ?_
  · exact mul_le_mul_of_nonneg_right (by linarith [hG.large]) (Nat.cast_nonneg n)
  rwa [h.angle]

end XXZ.Step70.Smooth
end

/-! Use precisely the same ordering and weights as in the subsequent
determinant comparison. The compact set and the number of factors
depend on the finite list of rows and not on the sample. -/
noncomputable section
open Real Filter Set
open scoped Topology Classical
namespace XXZ.Step70.Smooth
open Angles Angles.Potential Angles.Contour Angles.Contour.Extension Angles.Assignment
open Volume Step33 Step37.FcWronskian Step65.Ray Step68.Selected
variable {α a D R B E c l M L δ : ℝ}
  {hα : α ∈ Ioo (0:ℝ) 1} {hi : Irrational α} {n k : ℕ}

abbrev factorCount (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α) (k : ℕ) :=
  Fintype.card (species hα hi k α).Term

def margin (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α) (k : ℕ) (l M L δ : ℝ) :=
  slopeCost (l/4) M (totalLength α k) + L + factorCount hα hi k * (2*(exp M/δ))

set_option maxHeartbeats 900000 in
theorem finite_window (hδ : 0 < δ)
    (hh : ∀ (t : (species hα hi k α).Term) e,
      4*δ ≤ ‖Complex.exp (-safe ((species hα hi k a).θ t e))-1‖)
    (hG : Global n a D R) (hS : Scale n a l M (poly 6 n))
    (hB : Window.remainderCost (atAngle a) (l/4) M ≤ B)
    (h₀ : 195*6 ≤ B) (h₁ : 1 ≤ log n) (hK : 10 ≤ poly 6 n) (hc : 1 ≤ c*n)
    (he : assignmentError n/2 ≤ ((poly 6 n)^34)⁻¹)
    (hg : 2*assignmentError n ≤ 1)
    (hlog : ((factorCount hα hi k * complexity (segment M) δ (compact M) hδ : ℕ):ℝ)*
      ((21*6+3)/log 2+1) ≤ log n)
    (hk : 16*(factorCount hα hi k*(2*(exp M/δ))) ≤ n)
    (hprice : exp M/δ ≤ poly 6 n) :
    WindowConclusion (a:=a) hα hi n k D (7*R) B (margin hα hi k l M L δ) c l M L := by
  intro q b p f Z s u w A z h hw hu hl hd hsize
  have r := h.regular hw.lifted hw.separated hw.isolated hS hu
  have hs := h.shifted hw hS
  refine ⟨?_,actual_geometry h r hG hB,h.nonzero_gap r⟩
  have hW := actual_weights h r hw hG hd hg
  have hsmall : exp (R*n) ≤ price (7*R) n * price (7*R) n := by
    rw [price,←exp_add,exp_le_exp,←add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith [hG.large]) (Nat.cast_nonneg n)
  obtain ⟨hJ,Y,hY,hy⟩ := hG.jacobian s u
  rw [←h.angle] at hJ hY ⊢
  let j := fun i : StringIndex k Z => i.1
  let x := fun i : StringIndex k Z => i.2.val
  have hx (i : StringIndex k Z) : 0 ≤ x i := hS.low.le.trans (hw.separated.lower i)
  have hn (i : StringIndex k Z) : x i < ((⌈M⌉₊ + 1 : ℕ):ℝ) := by
    push_cast
    exact lt_of_le_of_lt (hu i) (by linarith [Nat.le_ceil M])
  let F := (species hα hi k a).samples j x hx hn hu hh
  let v := sampled F hu
  have hv : v.indices.card = factorCount hα hi k := Finset.card_univ
  have hp : 0 ≤ assignmentError n/2 := (half_pos (exp_pos _)).le
  refine Window.Arrangement.conditions (B₀:=6) r h.factor h.transfer.symm h.homogeneous
    hs (h.close hw.lifted) hp he hW le_rfl h₀ (fun i j => (hJ i j).trans hsmall)
      hY (fun i j => (hy i j).trans hsmall) v ?_ ?_ (compact M) hδ (exp_pos _).le
      (by norm_num) hK h₁ ?_ ?_ hprice hsize
  · intro i t _ hdist
    rw [double_formula _ _ _ _ _ _ _ hdist,h.angle]
    exact (species hα hi k a).samples_mat j x hx hn hu hh i t
  · refine centre_lower h r hw hs hK hc he v hδ ?_ hl
    rw [hv]
    exact le_rfl
  · rwa [hv]
  rwa [hv]

end XXZ.Step70.Smooth
end

/-! Choose the common exponential rate first and only then fix
the finite window. All the remaining inequalities follow by passage
to sufficiently large samples. -/
noncomputable section
open Real Filter Set
open scoped Topology Classical
namespace XXZ.Step70.Smooth
open Angles Angles.Potential Angles.Assignment Volume Step65.Ray

theorem sixth {n : ℕ} (hn : 0 < n) : poly 6 n = (n:ℝ)^6 := by
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  rw [poly,show (6:ℝ)=↑(6:ℕ) by norm_num,exp_nat_mul,exp_log hp]

set_option maxRecDepth 4096 in
theorem window {α c : ℝ} {β : ℕ → ℝ} (hα : α ∈ Ioo (0:ℝ) 1)
    (hi : Irrational α) (hβ : Tendsto β atTop (𝓝 α)) (hc : 0 < c)
    (ht : ∀ᶠ n in atTop, Termwise.admissible c n (β n)) (D : ℝ) :
    WindowTheorem hα hi β D := by
  obtain ⟨R,hR,hG⟩ := global_bounds hα hβ hc ht D
  refine ⟨7*R,by linarith,?_⟩
  intro k l M L hl hM
  obtain ⟨δ,hδ,hh⟩ := shifts hα hi hβ k
  let Y := 4*(∑ j ∈ Finset.range k, ((ordinaryRow α j).len:ℝ))+3
  let F := fun x => Window.remainderCost (atAngle x) (l/4) M
  let B := max (max (7*R) Y) (max (F α+1) (195*6))
  have hB : 195*6 ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  have hz : ContinuousAt F α := by
    have hs := (pivots 0 hα hi).sinh_ne
    have hd : ContinuousAt (fun x => Complex.sinh (atAngle x)) α := by
      unfold atAngle
      fun_prop
    exact continuousAt_const.add ((hd.norm.log (norm_ne_zero_iff.mpr hs)).abs)
  have hF := (hz.tendsto.comp hβ).eventually_lt_const
    ((lt_add_one (F α)).trans_le ((le_max_left _ _).trans (le_max_right _ _) : F α + 1 ≤ B))
  refine ⟨B,margin hα hi k l M L δ,(le_max_left _ _).trans (le_max_left _ _),
    (le_max_right _ _).trans (le_max_left _ _),?_⟩
  intro t ht'
  have hn := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hlog := tendsto_log_atTop.comp hn
  have h₆ := (tendsto_pow_atTop (α:=ℝ) (by decide : (6:ℕ) ≠ 0)).comp hn
  let rank := ((factorCount hα hi k * complexity (segment M) δ (compact M) hδ : ℕ):ℝ)*
    ((21*6+3)/log 2+1)
  let coeff := (16:ℝ)*(factorCount hα hi k*(2*(exp M/δ)))
  filter_upwards [hG,scale_eventual hα hi hβ hc ht hl hM,hh,hF,
      hlog.eventually (eventually_ge_atTop 1),hlog.eventually (eventually_ge_atTop rank),
      hn.eventually (eventually_ge_atTop coeff),hn.eventually (eventually_ge_atTop (1/t)),
      h₆.eventually (eventually_ge_atTop 10),h₆.eventually (eventually_ge_atTop (exp M/δ)),
      error_power 204,error_power 1,eventually_ge_atTop 2] with n hg hs hh hf h₁ hr hk ht hK hp he hw hn'
  have h₂ : (2:ℝ) ≤ n := by exact_mod_cast hn'
  have hn₀ : 0 < (n:ℝ) := by linarith
  have hp' := sixth (show 0 < n by omega)
  rw [←hp'] at hs
  refine @finite_window α (β n) D R B t l M L δ hα hi n k hδ hh hg hs (le_of_lt hf)
    hB h₁ ?_ ?_ ?_ ?_ hr hk ?_
  · rw [hp']; exact hK
  · rw [mul_comm]
    exact (div_le_iff₀ ht').mp ht
  · rw [hp',←pow_mul,←one_div]
    exact (half_le_self (exp_pos _).le).trans he.le
  · rw [pow_one,lt_div_iff₀ hn₀] at hw
    exact (mul_le_mul_of_nonneg_right h₂ (show 0 ≤ assignmentError n from (exp_pos _).le)).trans
      ((mul_comm _ _).trans_le hw.le)
  rw [hp']; exact hp

end XXZ.Step70.Smooth
end



