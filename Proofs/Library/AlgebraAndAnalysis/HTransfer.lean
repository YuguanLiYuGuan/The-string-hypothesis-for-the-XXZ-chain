import XXZ.PhaseFourSiteNodeValues
/-! Appendix A.2 of the frozen 93B manuscript. Ordered complex sites.
The proof adapts the homogeneous calculation of PhaseFourSiteNodeRapid
and PhaseFourSiteNodeBounds in this project. -/
noncomputable section
open Complex Matrix Filter Finset
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Paper93B.H
open Bethe Step33 Step37 Step37.FcWronskian Step60.Fusion Step61.Site Step61.Site.Node
open Step61.Site.Fusion Step61.Orbit Step61.Chart
set_option maxHeartbeats 1300000
variable {I : Type} [DecidableEq I] {n : ℕ} {z u r : ℂ} {P : Formula n}

def tilted (i j : I) (z v r : ℂ) (w : SpinAmplitudes I) : SpinAmplitudes I :=
  fun x => if x i = x j then Node.a (v+z) r * w x
    else Node.a v r*w x + r*sinh z*swapSpin i j w x

def passes (i : I) (z : ℂ) (φ : I → ℂ) : List I → ℂ → SpinAmplitudes I → SpinAmplitudes I
  | [], _, w => w
  | j::l,r,w => tilted i j z (-φ j) r (passes i z φ l r (tilted i j z (φ j) r w))

def transfer (θ : FcSite n) (z r : ℂ) : FcMat n := fun i j =>
  partialTrace (passes none z (Option.elim' 0 θ) (indices n) r) (basisAmplitude j) (sectorBits i)

theorem gate_value' (hr : r=2*exp (-u)) (hs : sinh z ≠ 0) (i j : I) (c v : ℂ)
    (w : SpinAmplitudes I) :
    tilted i j z v r (c • w) = (r*sinh z*c) • localR i j z (u+v) w := by
  funext x
  simp only [tilted,localR,Pi.smul_apply,smul_eq_mul,swapSpin,a_value hr,←add_assoc]
  split <;> field_simp

theorem passes_value (hr : r=2*exp (-u)) (hs : sinh z ≠ 0) (i : I) (φ : I → ℂ)
    (l : List I) (c : ℂ) (w : SpinAmplitudes I) :
    passes i z φ l r (c • w) =
      ((r*sinh z)^(2*l.length)*c) • inhomogeneousSpinRow i z φ l u w := by
  induction l generalizing c w with
  | nil => simp [passes,inhomogeneousSpinRow]
  | cons j l ih =>
    rw [passes,gate_value' hr hs,ih,gate_value' hr hs,inhomogeneousSpinRow,sub_eq_add_neg,
      List.length_cons,Nat.mul_succ,pow_add]
    congr 1
    ring

theorem transfer_value (θ : FcSite n) (hr : r=2*exp (-u)) (hs : sinh z ≠ 0) :
    transfer θ z r = (r*sinh z)^(2*(2*n)) • inhomogeneousSectorTransfer (2*n) n z θ u := by
  have he := passes_value hr hs none (Option.elim' 0 θ) (indices n) 1
  simp only [one_smul,mul_one,indices,List.length_map,List.length_ofFn] at he
  ext i j
  simp only [transfer,indices,partialTrace,he,Matrix.smul_apply,Pi.smul_apply,smul_eq_mul,
    inhomogeneousSectorTransfer,mul_add]

theorem tilted_diff (i j : I) (z v : ℂ) (w : ℂ → SpinAmplitudes I)
    (hw : ∀ x, Differentiable ℂ (fun r => w r x)) (x : I → Bool) :
    Differentiable ℂ (fun r => tilted i j z v r (w r) x) := by
  by_cases he : x i = x j
  · simp only [tilted,if_pos he,Node.a];fun_prop
  simp only [tilted,if_neg he,Node.a,swapSpin];fun_prop

theorem passes_diff (i : I) (z : ℂ) (φ : I → ℂ) (l : List I) (w : ℂ → SpinAmplitudes I)
    (hw : ∀ x, Differentiable ℂ (fun r => w r x)) (x : I → Bool) :
    Differentiable ℂ (fun r => passes i z φ l r (w r) x) := by
  induction l generalizing w x with
  | nil => exact hw x
  | cons j l ih =>
    exact tilted_diff i j z (-φ j) (fun r => passes i z φ l r (tilted i j z (φ j) r (w r)))
      (ih _ (tilted_diff i j z (φ j) w hw)) x

theorem transfer_diff (θ : FcSite n) (z : ℂ) (s t : Word n) :
    Differentiable ℂ (fun r => transfer θ z r s t) := by
  have hh (b : Bool) := passes_diff none z (Option.elim' 0 θ) (indices n)
    (fun _ => auxKet b (basisAmplitude t)) (fun _ => differentiable_const _) (addAux b (sectorBits s))
  exact (hh false).add (hh true)

theorem tilted_bound {v : ℂ} (hv : ‖v‖ ≤ 1/8) (hz : |z.re| ≤ 1/2) (hr : ‖r‖ ≤ 1) (i j : I) {B : ℝ} (hb : 0 ≤ B)
    {w : SpinAmplitudes I} (hw : ∀ x, ‖w x‖ ≤ B) (x : I → Bool) :
    ‖tilted i j z v r w x‖ ≤ 10*B := by
  have hv₀ : |v.re| ≤ 1 := by linarith [abs_re_le_norm v]
  have hv₁ : |(v+z).re| ≤ 1 := by rw [add_re]; linarith [abs_add_le v.re z.re,abs_re_le_norm v]
  rw [tilted]
  split
  · rw [norm_mul]
    exact mul_le_mul ((a_bound hv₁ hr).1.trans (show (6:ℝ) ≤ 10 by norm_num)) (hw x) (norm_nonneg _) (by norm_num)
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,norm_mul]
  have he := mul_le_mul (a_bound hv₀ hr).1 (hw x) (norm_nonneg _) (by norm_num)
  have hh := mul_le_mul ((mul_le_of_le_one_left (norm_nonneg _) hr).trans (sinh_bound (show |z.re| ≤ 1 by linarith)))
    (hw (x ∘ Equiv.swap i j)) (norm_nonneg _) (by norm_num)
  unfold swapSpin
  linarith

theorem passes_bound {φ : I → ℂ} (ht : ∀ i, ‖φ i‖ ≤ 1/8) (hz : |z.re| ≤ 1/2) (hr : ‖r‖ ≤ 1) (i : I) (l : List I)
    {B : ℝ} (hb : 0 ≤ B) {w : SpinAmplitudes I} (hw : ∀ x, ‖w x‖ ≤ B) (x : I → Bool) :
    ‖passes i z φ l r w x‖ ≤ 10^(2*l.length)*B := by
  induction l generalizing B w x with
  | nil => simpa [passes] using hw x
  | cons j l ih =>
    rw [passes]
    apply (tilted_bound (v:=-φ j) (by simpa using ht j) hz hr i j (by positivity)
      (ih (B:=10*B) (by positivity) (tilted_bound (ht j) hz hr i j hb hw)) x).trans
    rw [List.length_cons,Nat.mul_succ,pow_add]
    exact le_of_eq (by ring)

theorem transfer_bound {θ : FcSite n} (ht : ∀ i, ‖θ i‖ ≤ 1/8) (hz : |z.re| ≤ 1/2) (hr : ‖r‖ ≤ 1) (s t : Word n) :
    ‖transfer θ z r s t‖ ≤ 2*10^(2*(2*n)) := by
  have hp : ∀ i, ‖Option.elim' 0 θ i‖ ≤ 1/8 := by
    intro i
    cases i with
    | none => simp
    | some j => exact ht j
  have hh (b : Bool) := passes_bound hp hz hr none (indices n) (B:=1) (by norm_num)
    (w:=auxKet b (basisAmplitude t)) (fun x => by simp only [auxKet,basisAmplitude];split_ifs <;> simp)
    (addAux b (sectorBits s))
  simp only [mul_one,indices,List.length_map,List.length_ofFn] at hh
  apply (norm_add_le _ _).trans
  exact (add_le_add (hh false) (hh true)).trans_eq (by ring)


end XXZ.Paper93B.H
end
