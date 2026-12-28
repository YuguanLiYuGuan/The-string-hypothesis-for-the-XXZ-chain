import StringsIX.ImpSinglet
import StringsIX.ImpImplicit
import StringsIX.ImpCommute
import StringsIX.ImpTransfer

/-! At zero displacement the fundamental transfer is rank one.
Its nonzero eigenvalue is exp(−z/2)(1+exp z)(−s(η)^2)^n.
The implicit function theorem therefore gives a simple eigenline
for all thermal parameters sufficiently close to zero. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
open Bethe Step61.Site.Fusion Step61.Site.Fusion.Spin
open Singlet
variable {ι : Type} [DecidableEq ι] {n : ℕ} {W : Q.Weights}

theorem add_action (f : ℂ → ℂ) (m : ℕ) (η q : ℂ) (v : ι → ℂ) (a : List ι)
    (w u : SpinAmplitudes ι) (x : ι → Bool) :
    action f m η q v a (w+u) x = action f m η q v a w x + action f m η q v a u x := by
  rw [action,action,action,←Finset.sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [←mul_add]
  congr 1
  suffices ∀ l y, ordered f m η v a (slot k (w+u)) l y =
      ordered f m η v a (slot k w) l y + ordered f m η v a (slot k u) l y from this k x
  induction a with
  | nil => intro l y; by_cases h : l=k <;> simp [ordered,slot,h]
  | cons i a ih =>
    intro l y
    change localAction f m η (v i) i (ordered f m η v a (slot k (w+u))) l y =
      localAction f m η (v i) i (ordered f m η v a (slot k w)) l y +
      localAction f m η (v i) i (ordered f m η v a (slot k u)) l y
    simp only [localAction,ih]
    split_ifs <;> ring

/-- Unnormalized fundamental column at the stated spectral argument. -/
def basic (W : Q.Weights) (z : ℝ) (n : ℕ) (y : ℂ) (b : Variables n) :=
  column W z (shift W b) (pairs n) 1 y

theorem basic_smul (z : ℝ) (y : ℂ) (b : Variables n) (t : ℂ) (w : SpinAmplitudes (Sites n)) :
    basic W z n y b (t • w) = t • basic W z n y b w := by
  funext x
  exact column_smul _ _ _ _ _ _ _ _

theorem basic_affine (W : Q.Weights) (z : ℝ) (n : ℕ) (y : ℂ) :
    LocalLine.Affine (basic W z n y) := by
  intro b u h t
  funext x
  simp only [basic,column,add_action,action_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem basic_analytic (W : Q.Weights) (z : ℝ) (n : ℕ) (y : ℂ) (w : SpinAmplitudes (Sites n)) :
    AnalyticAt ℂ (fun p : Variables n × SpinAmplitudes (Sites n) => basic W z n y p.1 p.2) (0,w) := by
  apply analyticAt_pi_iff.mpr
  intro x
  exact column_analytic W z (pairs n) 1 (p:=(0,w))
    (ξ:=fun p : Variables n × SpinAmplitudes (Sites n) => shift W p.1) (y:=fun _ => y)
    (w:=Prod.snd) (fun i => (shift_analytic W (0:Variables n) i).comp
      (f:=Prod.fst) (x:=((0:Variables n),w)) analyticAt_fst)
    analyticAt_const (fun u => ((ContinuousLinearMap.proj
      (R:=ℂ) (φ:=fun _ : Singlet.State n => ℂ) u).analyticAt w).comp (x:=((0:Variables n),w)) (f:=Prod.snd) analyticAt_snd) x

theorem basic_zero (W : Q.Weights) (z : ℝ) (w : SpinAmplitudes (Sites n)) (x : Singlet.State n) :
    basic W z n 0 0 w x =
      twist z 1 * (through W (List.finRange n) (slot false.toNat w) false.toNat x +
        exp z * through W (List.finRange n) (slot true.toNat w) true.toNat x) := by
  simp [basic,column,action,sum_range_succ,through,pairs,coordinates]

theorem rank_one (W : Q.Weights) (z : ℝ) (n : ℕ) (w : SpinAmplitudes (Sites n)) :
    basic W z n 0 0 w = basic W z n 0 0 w (canonical n) • Singlet.amplitude := by
  funext x
  simp only [Pi.smul_apply,smul_eq_mul,basic_zero]
  rw [range_all W (slot false.toNat w) false x,range_all W (slot true.toNat w) true x]
  ring

theorem value (W : Q.Weights) (z : ℝ) (n : ℕ) :
    basic W z n 0 0 Singlet.amplitude (canonical n) =
      twist z 1 * (1+exp z) * (-(W.s W.η^2))^n := by
  have h : Singlet.amplitude (canonical n) = 1 := by simp [Singlet.amplitude,Singlet.entry,canonical,Singlet.sign]
  rw [basic_zero,through_amplitude W _ false false,through_amplitude W _ true true]
  simp only [↓reduceIte,h,List.length_finRange]
  ring

theorem nonzero (hw : W.s W.η ≠ 0) (z : ℝ) (n : ℕ) :
    basic W z n 0 0 Singlet.amplitude (canonical n) ≠ 0 := by
  have hz : 1+exp z ≠ 0 := by
    rw [←ofReal_exp,←ofReal_one,←ofReal_add]
    exact ofReal_ne_zero.mpr (by positivity)
  rw [value]
  exact mul_ne_zero (mul_ne_zero (exp_ne_zero _) hz)
    (pow_ne_zero n (neg_ne_zero.mpr (pow_ne_zero 2 hw)))

theorem exists_local (hw : W.s W.η ≠ 0) (z : ℝ) (n : ℕ) :
    ∃ w : Variables n → SpinAmplitudes (Sites n), w 0 = Singlet.amplitude ∧ AnalyticAt ℂ w 0 ∧
      ∀ᶠ b in 𝓝 0, LocalLine.Simple (basic W z n 0) (canonical n) b (w b) :=
  LocalLine.exists_simple (basic_affine W z n 0) (basic_analytic W z n 0 Singlet.amplitude)
    (rank_one W z n) (nonzero hw z n)

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.add_action
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.basic_affine
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.basic_analytic
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.rank_one
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.value
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.nonzero
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.exists_local
end XXZ.AnnalsGibbs.Distinct.ColumnTrace
end

/-! The normalized analytic branch of the basic operator at y=0
is a common eigenline by commutation. Its restriction to the other
auxiliary dimensions gives the required finite transfer coefficients. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
open Bethe Singlet
variable {W : Q.Weights} {n : ℕ} {z : ℝ}

theorem mem_pairs (i : Sites n) : i ∈ pairs n := by
  obtain ⟨i,b⟩ := i
  cases b <;> simp [pairs]

theorem fundamental_commute (hW : Physical W) (z : ℝ)
    (b : Variables n) (y r : ℂ) (w : SpinAmplitudes (Sites n)) :
    basic W z n y b (basic W z n r b w) =
      basic W z n r b (basic W z n y b w) := by
  let θ := fun i => -(shift W b i)/2
  let u := fun t : ℂ => (-t-W.η)/2
  let A := fun t => action W.s 1 W.η (exp z) (fun i => u t-θ i) (pairs n)
  have hc : A y (A r w) = A r (A y w) := by
    obtain ⟨a,ha⟩ := hW
    unfold A
    rw [ha]
    exact scaled_commute (pairs_nodup n) mem_pairs W.η θ (exp z) _ _ a w
  have he (t : ℂ) (v : SpinAmplitudes (Sites n)) :
      basic W z n t b v = twist z 1 • A t v := by
    have hs : shifted W (shift W b) 1 t = fun i => u t-θ i := by
      funext i
      unfold shifted u θ
      push_cast
      ring
    funext x
    rw [basic,column,hs]
    rfl
  rw [he r w,he y w,basic_smul,basic_smul,he,he,hc]

theorem preserves (hW : Physical W) {b : Variables n} {w : SpinAmplitudes (Sites n)}
    (h : LocalLine.Simple (basic W z n 0) (canonical n) b w) :
    (values W b (canonical n) w).Line W z where
  nodup := pairs_nodup n
  normalized := h.normalized
  fundamental := by
    intro y
    change basic W z n y b w = basic W z n y b w (canonical n) • w
    apply h.unique
    rw [fundamental_commute hW,h.eigen,basic_smul,Pi.smul_apply,h.normalized,smul_eq_mul,mul_one]

/-- Fix the germ by taking the branch through the tensor product
of singlets. In addition to the joint eigenvalue equation record
the one-dimensional eigenspace of the fundamental operator at 0. -/
theorem thermal_exists (hW : Physical W) (hw : W.s W.η ≠ 0) (z : ℝ) (n : ℕ) :
    ∃ A : Branch W z n, A.x = canonical n ∧ A.w 0 = Singlet.amplitude ∧
      ∀ᶠ b in 𝓝 0, LocalLine.Simple (basic W z n 0) A.x b (A.w b) := by
  obtain ⟨w,h₀,ha,hs⟩ := exists_local hw z n
  let A : Branch W z n :=
    { x := canonical n
      w := w
      analytic := fun u => analyticAt_pi_iff.mp ha u
      line := hs.mono fun _ h => preserves hW h }
  exact ⟨A,rfl,h₀,hs⟩

def thermal (hW : Physical W) (hw : W.s W.η ≠ 0) (z : ℝ) (n : ℕ) :=
  (thermal_exists hW hw z n).choose

def matrixCoefficients (hW : Physical W) (hw : W.s W.η ≠ 0) (z : ℝ) (n : ℕ) : Transfer W n :=
  (thermal hW hw z n).transfer hW hw

theorem thermal_spec (hW : Physical W) (hw : W.s W.η ≠ 0) (z : ℝ) (n : ℕ) :
    let A := thermal hW hw z n
    A.x = canonical n ∧ A.w 0 = Singlet.amplitude ∧
      ∀ᶠ b in 𝓝 0, LocalLine.Simple (basic W z n 0) A.x b (A.w b) :=
  (thermal_exists hW hw z n).choose_spec

theorem thermal_value (hW : Physical W) (hw : W.s W.η ≠ 0) (z : ℝ) (n : ℕ) :
    (thermal hW hw z n).q 2 0 0 = twist z 1 * (1+exp z) * (-(W.s W.η^2))^n := by
  obtain ⟨hx,hv,_⟩ := thermal_spec hW hw z n
  let A := thermal hW hw z n
  change basic W z n 0 0 (A.w 0) A.x = _
  unfold A
  rw [hx,hv,value]

theorem thermal_eigen (hW : Physical W) (hw : W.s W.η ≠ 0) (z : ℝ) (n : ℕ) :
    let A := thermal hW hw z n
    ∀ᶠ b in 𝓝 0, ∀ (m : ℕ) (y : ℂ),
      column W z (shift W b) (pairs n) m y (A.w b) = A.q (m+1) y b • A.w b :=
  (thermal hW hw z n).eigen hW hw

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.fundamental_commute
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.preserves
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.thermal_exists
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.thermal
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.matrixCoefficients
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.thermal_spec
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.thermal_value
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.thermal_eigen
end XXZ.AnnalsGibbs.Distinct.ColumnTrace
end
