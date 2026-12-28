import StringsIX.CoreIXActual
import StringsIX.CoreIXActualZero
import StringsIX.CycleIXProduct
import StringsIX.NodeExpansion
import StringsIX.SelectSpectrum

/-! At resonance varying the boundary can select a different basis.
On a whole common transfer eigenspace, the same scalar is obtained for
the derivative. First prove this at regular spectral evaluations, treating
the zero of the cycle separately, and then apply continuity. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder.Fusion
open AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Bond
open Filter Matrix Complex Finset
open scoped Topology InnerProductSpace
set_option maxHeartbeats 1200000

variable (c : Model) {V W : c.Basis} {f g : c.Eigenvalues} {a q : c.Polys}

theorem angle_zero_cycle (hf : AtAngle c.per c.L c.N c.t c.b c.d V f a)
    (hm : c.m = 1) (i : c.Site) (hr : c.RegularAt (a i) c.w) (hp : c.product (f i) = 0) :
    c.element V i (derivM c.M) = c.lambda := by
  obtain ⟨e⟩ := c.lift hf
  have hn : c.RegularAt (e.Q i 0) c.w := by rw [e.Q0]; exact hr
  let d := c.row (e.Q i) (e.aQ i) hn
  have ht : (Selection.equation c.per c.L c.N c.t c.b c.d (f i)).TQ
      (c.poly (e.Q i (c.arc c.t))) := by
    rw [c.arc_zero,e.Q0,← c.poly_eval c.t (f i)]
    exact (hf.fixed i).2.2.1
  have hq : ∀ j ≤ c.s+1, c.sample (e.Q i) (c.atW c.t 0) j ≠ 0 := by
    rw [c.atW0]
    exact c.sample_ne hn
  have hs := c.hs
  have hC : c.spec c.t (f i) 0 1 (c.s-1) = d.f 1 c.s 0 := by
    rw [c.spec_sum (a:=e.Q i) ht c.x0_off hq 1 (c.s-1) (by omega),
        c.atW0,show 1+(c.s-1) = c.s by omega]
    rfl
  have hz : c.omega*d.H 0 + d.f 1 c.s 0 = 0 := by
    rw [c.cycle hf.fixed i,c.edge_relation,hm,one_mul,hC] at hp
    have h := (mul_eq_zero.mp hp).elim id id
    have hh := c.h_ne 0
    field_simp at h
    change c.omega*c.h 0 0 + d.f 1 c.s 0 = 0
    linear_combination c.omega*h - d.f 1 c.s 0*c.sign
  have hper (z : ℂ) : d.q (0,z) c.s = c.omega*d.q (0,z) 0 := by
    have h := c.sample_period (e.Q i) 0 z 0
    rw [zero_add,add_zero] at h
    exact h
  have hm0 : d.U 0 = c.m := c.U_zero
  have he := eigen_deriv (U:=derivM c.M) (x:=fun j => deriv (fun z => e.X i z j) 0)
    (fun j k => (c.a_M j k).differentiableAt.hasDerivAt)
    (fun k => (e.aX i k).differentiableAt.hasDerivAt) d.dM.hasDerivAt
    (by rw [(c.angle_pointwise hf).1,d.M0,hm0])
    (c.M_action (x:=e.X i) (e.aQ i) hn (e.aX i) (e.along.mono fun _ h => h i))
  rw [e.X0] at he
  exact (c.element_eigen V i he).trans
    ((d.resonant_zero hper hz (hm0.trans hm)).trans c.lambda_eq)

theorem same_regular_derivative (hf : AtAngle c.per c.L c.N c.t c.b c.d V f a)
    (h : ¬ Nonresonant c.per c.L c.p c.s c.t c.b c.d)
    (i j : c.Site) (hij : f i = f j)
    (hr : ∀ k, c.RegularAt (a k) c.w) :
    c.element V i (derivM c.M) = c.element V j (derivM c.M) := by
  by_cases hp : c.product (f j) = 0
  · have hm := c.resonance_m h
    rw [c.angle_zero_cycle hf hm i (hr i) (by rwa [hij]),c.angle_zero_cycle hf hm j (hr j) hp]
  have h0 := (c.angle_pointwise hf).2.2 h
  have hv := c.op_entry hf.fixed i
  have hw := c.op_entry hf.fixed j
  rw [h0,map_zero,hij] at hv
  rw [h0,map_zero] at hw
  have he := mul_left_cancel₀ hp (add_right_cancel (hv.symm.trans hw))
  exact sub_left_inj.mp (sub_left_inj.mp he)

/-- Includes common eigenspaces with identically vanishing A and
individual zeros of any one Baxter sample. -/
theorem same_resonant_derivative (hf : AtAngle c.per c.L c.N c.t c.b c.d V f a)
    (h : ¬ Nonresonant c.per c.L c.p c.s c.t c.b c.d)
    (i j : c.Site) (hij : f i = f j) :
    c.element V i (derivM c.M) = c.element V j (derivM c.M) := by
  let D (z : ℂ) : c.Mat := derivM (c.slide z).M
  have hc (k) : ContinuousAt (fun z => c.element V k (D z)) 0 :=
    (c.element V k).continuous_of_finiteDimensional.continuousAt.comp' (f:=D) c.cont_dM
  have he := at_zero (hc i) (hc j) ((c.punctured_regular hf.fixed).mono fun z hz =>
    (c.slide z).same_regular_derivative hf h i j hij hz)
  have hd : D 0 = derivM c.M := c.at_center (fun d => derivM d.M)
  rwa [hd] at he

/-- Components in another joint frame can occur only for the same
function of the spectral parameter. -/
theorem common_transfer (hf : Fixed c.per c.L c.N c.t c.b c.d V f a)
    (hg : Fixed c.per c.L c.N c.t c.b c.d W g q) (i j : c.Site)
    (h : ⟪W j,V i⟫_ℂ ≠ 0) : g j = f i := by
  funext u
  exact line_support (B:=W) (f:=fun k => g k u) (v:=V i)
    (fun k => (hg k).1 u) ((hf i).1 u) j h

theorem resonant_derivative (hf : Fixed c.per c.L c.N c.t c.b c.d V f a)
    (hg : AtAngle c.per c.L c.N c.t c.b c.d W g q)
    (h : ¬ Nonresonant c.per c.L c.p c.s c.t c.b c.d) (i : c.Site) :
    derivM c.M *ᵥ (V i).ofLp = c.element V i (derivM c.M) • (V i).ofLp := by
  let d (j : c.Site) := c.element W j (derivM c.M)
  have he (j) : derivM c.M *ᵥ (W j).ofLp = d j • (W j).ofLp :=
    (c.angle_M_derivative hg j).2
  obtain ⟨k,hk⟩ := line_witness W (V.orthonormal.ne_zero i)
  suffices ha : (derivM c.M).toEuclideanLin (V i) = d k • V i by
    have hv : derivM c.M *ᵥ (V i).ofLp = d k • (V i).ofLp :=
      congrArg (WithLp.ofLp (p:=2)) ha
    rwa [c.element_eigen V i hv]
  refine (action_sum he (V i)).trans ?_
  conv_rhs => rw [← W.sum_repr' (V i),smul_sum]
  apply sum_congr rfl
  intro j _
  by_cases hj : ⟪W j,V i⟫_ℂ = 0
  · simp [hj]
  have hd : d j = d k := c.same_resonant_derivative hg h j k
    ((c.common_transfer hf hg.fixed i j hj).trans (c.common_transfer hf hg.fixed i k hk).symm)
  rw [hd,smul_comm]

theorem prescribed_derivative (hr : Rellich c.Site)
    (hf : Prescribed c.per c.L c.N c.p c.s c.t c.b c.d V f a) (i : c.Site) :
    derivM c.M *ᵥ (V i).ofLp = c.element V i (derivM c.M) • (V i).ofLp := by
  by_cases h : Nonresonant c.per c.L c.p c.s c.t c.b c.d
  · exact (c.angle_M_derivative (hf.1 h) i).2
  obtain ⟨W,g,q,hg⟩ := select_angle (L:=c.L) (M:=c.N) hr c.hn c.per c.b c.d
  exact c.resonant_derivative (hf.fixed c.hn) hg h i

#print axioms XXZ.StringsIX.Resonance.Model.angle_zero_cycle
#print axioms XXZ.StringsIX.Resonance.Model.same_resonant_derivative
#print axioms XXZ.StringsIX.Resonance.Model.resonant_derivative
#print axioms XXZ.StringsIX.Resonance.Model.prescribed_derivative
end XXZ.StringsIX.Resonance.Model
end
