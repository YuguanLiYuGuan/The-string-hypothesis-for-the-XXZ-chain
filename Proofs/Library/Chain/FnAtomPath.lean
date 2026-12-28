import InsMean

/-! At a fixed site require both records to be empty and the initial bit
to be false. The indicator selects the atom at which readBase evaluates a
function. Its insertion consumes no links. The exterior law is balanced
because all spins have the same initial and terminal values.
We use Integrable.indicator and integral_finsetSum from Mathlib 4.36.0,
leanprover-community/mathlib4 fc4f59e577feb1a4956671bc04ac18aaaf8cd842
(Apache-2.0). -/
noncomputable section
open MeasureTheory
open scoped Classical Matrix.Norms.L2Operator
namespace XXZ.AnnalsGibbs.Original.Insertion
open Product Step61.Site.Fusion.Spin.Pass Gibbs Gibbs.Bond
set_option maxHeartbeats 1300000
namespace EmptySite

variable {n L : ℕ}

def delta : H := RealPart.I siteLaw (deltaPath false)

def mark (Y : Stream) (p : ℕ) : ℂ :=
  if Y p = UnrestrictedRecord.lift (base false) then 1 else 0

def value (b z Δ : ℝ) (p : ℕ) (y : Bits L) (B : Fin L → UnrestrictedRecord) : ℝ :=
  if sampleSite y (UnrestrictedRecord.records B) p = UnrestrictedRecord.lift (base false)
  then UnrestrictedRecord.amplitude b z Δ y y B else 0

theorem value_integrable (b z Δ : ℝ) (p : ℕ) (y : Bits L) :
    Integrable (value b z Δ p y) (UnrestrictedRecord.bonds L) := by
  have h : Measurable (fun B : Fin L → UnrestrictedRecord =>
      sampleSite y (UnrestrictedRecord.records B) p) :=
    (UnrestrictedRecord.records_measurable _ _).prodMk
      ((UnrestrictedRecord.records_measurable _ _).prodMk measurable_const)
  refine ((UnrestrictedRecord.amplitude_integrable b z Δ y y).indicator
    (h (measurableSet_singleton (UnrestrictedRecord.lift (base false))))).congr
      (.of_forall fun B => ?_)
  simp only [Set.indicator,Set.mem_preimage,Set.mem_singleton_iff,value]

theorem balanced (L : ℕ) :
    Measure.pi (fun _ : Fin L => bal) = (UnrestrictedRecord.bonds L).restrict
      {B | ∀ i ∈ (Set.univ : Set (Fin L)), total (B i).events = 0} := by
  rw [UnrestrictedRecord.bonds,UnrestrictedRecord.pi_restrict_balance]
  simp [bal]

theorem mass_eq (b z Δ : ℝ) (p L : ℕ) :
    ((∫ B, ∑ y : Bits L, value b z Δ p y B ∂UnrestrictedRecord.bonds L : ℝ) : ℂ) =
    evaluate (fun _ : Fin L => bal) (fun y B => (value b z Δ p y B : ℂ)) := by
  rw [integral_finsetSum _ (fun y _ => value_integrable b z Δ p y),Complex.ofReal_sum,
    evaluate,balanced]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [integral_complex_ofReal]
  symm
  apply congrArg Complex.ofReal
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro B hB
  have h : ¬ UnrestrictedRecord.Accept y y B := by
    intro ha
    apply hB
    exact fun i _ => UnrestrictedRecord.accept_exterior ha (a := L) (c := 0)
      (fun _ _ => rfl) i (Or.inl i.isLt)
  simp [value,UnrestrictedRecord.amplitude,h]

theorem lift_base (s : Triple) :
    UnrestrictedRecord.lift s = UnrestrictedRecord.lift (base false) ↔ s = base false := by
  simp only [UnrestrictedRecord.lift,base,Prod.mk.injEq]
  change (UnrestrictedRecord.ofBalanced s.1 = UnrestrictedRecord.vacuum ∧
    UnrestrictedRecord.ofBalanced s.2.1 = UnrestrictedRecord.vacuum ∧ s.2.2 = false) ↔ _
  rw [UnrestrictedRecord.ofBalanced_eq_vacuum,UnrestrictedRecord.ofBalanced_eq_vacuum]
  exact ⟨fun h => Prod.ext h.1 (Prod.ext h.2.1 h.2.2),fun h => by rw [h]; exact ⟨rfl,rfl,rfl⟩⟩

def atBase (f : Triple → ℂ) (s : Triple) : ℂ :=
  (if s = base false then 1 else 0) * f s

theorem atBase_ae (Δ : ℝ) (w : Params) (q : ℕ) :
    ⇑(readBase ((pairStep Δ w ^ q) rightEnd) • delta) =ᵐ[siteLaw]
      atBase (rightDensity Δ w q) := by
  have h := at_atom (mass_base false) (rightDensity_ae Δ w q)
  rw [readBase_apply,h]
  filter_upwards [Lp.coeFn_smul (rightDensity Δ w q (base false)) delta,
    RealPart.I_ae (deltaPath false),deltaPath_ae false] with s he hi hs
  rw [he,Pi.smul_apply,smul_eq_mul,delta,hi,hs]
  by_cases hh : s = base false
  · subst s
    simp [atBase,unitPath]
  · simp [atBase,unitPath,hh]

theorem rep_base (Δ : ℝ) (w : Params) (q : ℕ) :
    Represents (fun _ : Fin q => bal) Δ w (fun Y => ∀ i, i ≤ q → closedSite Y i)
      (fun Y => mark Y 0) (atBase (rightDensity Δ w q)) := by
  intro s c F hF
  rw [atBase,← mul_assoc]
  apply rep_right Δ w q (fun _ => bal) (fun _ => rfl) s
  intro y B
  obtain ⟨Y,hY,e⟩ := hF y B
  refine ⟨Y,hY,fun h => ?_⟩
  rw [e h]
  simp only [mark,hY.start,lift_base]
  ring

theorem rep_site (Δ : ℝ) (w : Params) (p q : ℕ) :
    Represents (fun _ : Fin (q+p) => bal) Δ w (fun Y => ∀ i, i ≤ q+p → closedSite Y i)
      (fun Y => mark Y p) (rows Δ w p (atBase (rightDensity Δ w q))) := by
  have h := rep_pad Δ w p (fun _ : Fin (q+p) => bal) (fun _ _ => rfl) (rep_base Δ w q)
  refine h.restrict ?_ (fun Y => by simp [mark,shift])
  intro Y ht i hi
  by_cases h' : i < p
  · exact ht.1 _ h'
  have hs := ht.2 (i-p) (by omega)
  change closedSite Y (p+(i-p)) at hs
  rwa [show p+(i-p) = i by omega] at hs

theorem value_eq (b z Δ : ℝ) (p : ℕ) (y : Bits (n+1))
    (B : Fin (n+1) → UnrestrictedRecord) :
    let Y := sampleSite y (UnrestrictedRecord.records B)
    (∀ i, i ≤ n → closedSite Y i) →
    (value b z Δ p y B : ℂ) = pref (b,z) n *
      UnrestrictedRecord.firstWeight b z (Y 0) * along b z Δ Y 0 n *
        UnrestrictedRecord.finalWeight (Y n) * mark Y p := by
  intro Y h
  have ht : (fun i => UnrestrictedRecord.terminal
      (UnrestrictedRecord.recordSite y (UnrestrictedRecord.records B) i)) = y := by
    funext i
    rw [← sampleSite_eq]
    exact last_eq y B i (h _ (by omega))
  by_cases hm : Y p = UnrestrictedRecord.lift (base false)
  · rw [value,ite_eq_left hm,mark,ite_eq_left hm,mul_one,
      UnrestrictedRecord.amplitude_factorization,ite_eq_left ht,mul_one]
    dsimp only [Y,pref]
    rw [along_sample_eq]
    have h₀ := sampleSite_eq y (UnrestrictedRecord.records B) 0
    have hn := sampleSite_eq y (UnrestrictedRecord.records B) (Fin.last n)
    simp only [Fin.val_zero,Fin.val_last] at h₀ hn
    rw [h₀,hn]
  · rw [value,ite_eq_right hm,mark,ite_eq_right hm,mul_zero,Complex.ofReal_zero]

theorem mass_trace (b z Δ : ℝ) (p q : ℕ) :
    ((∫ B, ∑ y : Bits (q+p+1), value b z Δ p y B
        ∂UnrestrictedRecord.bonds (q+p+1) : ℝ) : ℂ) =
    pref (b,z) (q+p) *
      (readBase ((oneStep b Δ z ^ q) rightEnd) * leftEnd b z ((oneStep b Δ z ^ p) delta)) := by
  let μ := fun _ : Fin (q+p+1) => bal
  let F : Test (q+p+1) := fun y B => (value b z Δ p y B : ℂ)
  have hi (y : Bits (q+p+1)) : Integrable (F y) (Measure.pi μ) := by
    rw [show μ = fun _ => bal from rfl,balanced]
    exact (value_integrable b z Δ p y).ofReal.restrict
  have he : pairLeft (b,z) = leftEnd b z := by
    simp only [pairLeft,pairStep,left_read,complexLeft_real]
  have hl := left_rows Δ (b,z) p (atBase_ae Δ (b,z) q)
  rw [he,map_smul,map_smul,smul_eq_mul] at hl
  rw [mass_eq,show oneStep b Δ z = pairStep Δ (b,z) from rfl,hl,row,← integral_const_mul]
  refine answer_front μ F rfl _ ?_ hi
  intro i A
  rw [← mul_assoc]
  apply rep_site Δ (b,z) p q (empty,A,i)
  intro x D
  let y := Fin.cons (α:=fun _ => Bool) i x
  let B := Fin.cons (α:=fun _ => UnrestrictedRecord) (UnrestrictedRecord.ofBalanced A) D
  let Y := sampleSite y (UnrestrictedRecord.records B)
  have hw : Walk (empty,A,i) x D Y := walk_cons A i x D
  refine ⟨Y,hw,fun h => ?_⟩
  change (value b z Δ p y B : ℂ) = _
  have hv : UnrestrictedRecord.firstWeight b z (Y 0) =
      link b 0 z (base false) (empty,A,i) := by rw [hw.start,first_link]
  rw [value_eq b z Δ p y B h,hv]
  rfl

#print axioms mass_trace
end EmptySite
end XXZ.AnnalsGibbs.Original.Insertion
end
