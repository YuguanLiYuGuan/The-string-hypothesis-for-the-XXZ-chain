import XXZ.PhaseFourSiteExpansion

/-! Step 61 resolve §5. Read the zeroth and first coefficients in the
same orthogonal basis, with derivatives taken first in X and then in η. -/
noncomputable section
open Polynomial Matrix Complex Filter Finset
open scoped Topology
namespace XXZ.Step61.Site
open Step33 Step34 Step37 Step60.Direct Step60.Fusion Step60.Free Orbit Chart
  Fixed Fixed.Comparison Arithmetic.Axis

variable {n m d : ℕ} {U : Mat n} {H : ℂ → Sq n ℂ}
    {A B : Word n → ℂ → ℂ[X]} {τ : Word n → ℂ → ℂ → ℂ}

def coeffValue (U : Mat n) (H : ℂ → Sq n ℂ) (i : Word n) (j : ℕ) (z : ℂ) :=
  RealPoint.eigen (toComplex U) H (RealPoint.value (transferCoeff n j)) (2*cosh z) i

theorem Homogeneous.expanded (h : Homogeneous n m d U H A B τ) (hs : sinh (angle d m) ≠ 0)
    (i : Word n) (u : ℂ) : (fun z => τ i z u) =ᶠ[𝓝 (angle d m)] fun z =>
      ∑ j ∈ range (2*(2*n)+1), factor n j z u * coeffValue U H i j z := by
  have ha := h.frame.action
  rw [center_eq] at ha
  have ht : ContinuousAt (fun z => 2*cosh z) (angle d m) := by fun_prop
  filter_upwards [ht.eventually ha,h.eigen,(h.frame.line i).nonzero,
    continuous_sinh.continuousAt.eventually_ne hs] with z hz he hv hs'
  have hc (j : ℕ) : RealPoint.value (transferCoeff n j) (2*cosh z) *ᵥ column H i z =
      coeffValue U H i j z • column H i z := by
    funext k
    have e := congrArg (fun D : Sq n ℂ => D k i) (hz.2 _ (transferCoeff_mem_order _ j))
    rw [mul_diagonal] at e
    exact e.trans (mul_comm _ _)
  have e := he i u
  simp only [expansion _ hs',sum_mulVec,smul_mulVec,hc,smul_smul,← Finset.sum_smul] at e
  exact smul_left_injective ℂ hv e.symm

def Same (α : ℂ) (f g : ℂ → ℂ) :=
  f α = g α ∧ ∃ t, HasDerivAt f t α ∧ HasDerivAt g t α

namespace Same
variable {α : ℂ} {f g a b : ℂ → ℂ}

theorem add (h : Same α f g) (k : Same α a b) :
    Same α (fun z => f z+a z) (fun z => g z+b z) := by
  obtain ⟨h₀,t,hf,hg⟩ := h
  obtain ⟨k₀,s,ha,hb⟩ := k
  exact ⟨by simp only [h₀,k₀],_,hf.add ha,hg.add hb⟩

theorem mul (h : Same α f g) (k : DifferentiableAt ℂ a α) :
    Same α (fun z => a z*f z) (fun z => a z*g z) := by
  obtain ⟨h₀,t,hf,hg⟩ := h
  refine ⟨by simp only [h₀],_,k.hasDerivAt.mul hf,?_⟩
  rw [h₀]
  exact k.hasDerivAt.mul hg

theorem sum {F G : ℕ → ℂ → ℂ} (s : Finset ℕ) (h : ∀ i, Same α (F i) (G i)) :
    Same α (fun z => ∑ i ∈ s, F i z) (fun z => ∑ i ∈ s, G i z) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact ⟨rfl,_,hasDerivAt_const _ _,hasDerivAt_const _ _⟩
  | @insert i s hi ih => simp only [sum_insert hi];exact (h i).add ih

theorem congr (h : Same α f g) (ha : a =ᶠ[𝓝 α] f) (hb : b =ᶠ[𝓝 α] g) :
    Same α a b := by
  obtain ⟨h₀,t,hf,hg⟩ := h
  exact ⟨ha.eq_of_nhds.trans (h₀.trans hb.eq_of_nhds.symm),t,
    hf.congr_of_eventuallyEq ha,hg.congr_of_eventuallyEq hb⟩

end Same

def values (U : Mat n) (x : ℝ) (i : Word n) (j : ℕ) := (Uᵀ * opCoeff n x j * U) i i
def slopeValues (U : Mat n) (x : ℝ) (i : Word n) (j : ℕ) := (Uᵀ * opSlope n x j * U) i i

theorem PhysicalFrame.coefficient (h : PhysicalFrame (center d m) U H)
    (i : Word n) (j : ℕ) :
    coeffValue U H i j (angle d m) = values U (center d m) i j ∧
    HasDerivAt (coeffValue U H i j) (slopeValues U (center d m) i j * (2*sinh (angle d m)))
      (angle d m) := by
  obtain ⟨b,c,hb,hc,hd⟩ := h.slopes
  obtain ⟨h₁,h₂⟩ := hb j i
  rw [center_eq] at h₁ h₂
  constructor
  · rw [values,Matrix.mul_assoc,hc,←Matrix.mul_assoc,h.ortho,one_mul,diagonal_apply_eq]
    exact h₁
  rw [slopeValues,hd j i i rfl,diagonal_apply_eq]
  exact h₂.comp (angle d m) ((hasDerivAt_cosh _).const_mul 2)

theorem Homogeneous.equalJet (h : Homogeneous n m d U H A B τ)
    (hm : 2 ≤ m) (hd : d.Coprime m) {i k : Word n}
    (hv : values U (center d m) i = values U (center d m) k)
    (hs : slopeValues U (center d m) i = slopeValues U (center d m) k) :
    FirstOrder.EqualJet (angle d m) (τ i) (τ k) := by
  have hn : sinh (angle d m) ≠ 0 := by
    simpa using angle_regular (by omega : 0 < m) hd 1 (by omega) hm
  have he (j : ℕ) : Same (angle d m) (coeffValue U H i j) (coeffValue U H k j) := by
    obtain ⟨hi,hi'⟩ := h.frame.coefficient i j
    obtain ⟨hk,hk'⟩ := h.frame.coefficient k j
    rw [hv] at hi
    rw [hs] at hi'
    exact ⟨hi.trans hk.symm,_,hi',hk'⟩
  have ht (u : ℂ) : Same (angle d m) (fun z => τ i z u) (fun z => τ k z u) := by
    have hf (j : ℕ) : DifferentiableAt ℂ (fun z => factor n j z u) (angle d m) := by
      unfold factor
      fun_prop (disch := exact pow_ne_zero _ hn)
    exact (Same.sum (range (2*(2*n)+1)) (fun j => (he j).mul (hf j))).congr
      (h.expanded hn i u) (h.expanded hn k u)
  refine ⟨funext (fun u => (ht u).1),fun u => ?_⟩
  obtain ⟨_,hi,hk⟩ := (ht u).2
  exact hi.deriv.trans hk.deriv.symm

theorem Homogeneous.compressed (h : Homogeneous n m d U H A B τ)
    (hn : 0 < n) (hm : 2 ≤ m) (hd : d.Coprime m) {i k : Word n}
    (hv : values U (center d m) i = values U (center d m) k)
    (hs : slopeValues U (center d m) i = slopeValues U (center d m) k) :
    A i (angle d m) = A k (angle d m) ∧ B i (angle d m) = B k (angle d m) :=
  h.same_pair hn hm hd (h.equalJet hm hd hv hs)

theorem Homogeneous.separates (h : Homogeneous n m d U H A B τ)
    (hn : 0 < n) (hm : 2 ≤ m) (hd : d.Coprime m)
    (hi : Function.Injective (fun i => (A i (angle d m), B i (angle d m)))) :
    Function.Injective (fun i => (values U (center d m) i, slopeValues U (center d m) i)) := by
  intro i k e
  obtain ⟨ha,hb⟩ := h.compressed hn hm hd (congrArg Prod.fst e) (congrArg Prod.snd e)
  exact hi (Prod.ext ha hb)

end XXZ.Step61.Site

