import ReadHighRegular
import ReadHighRestriction
import XXZ.PhaseFourSiteStripConnected
import Mathlib.Topology.Algebra.Module.Cardinality

/-! Reading edition §5, 12_endpoints.tex, the Yang–Baxter identity at
the extra site. Common real translation of r and w preserves r-w and v.
The countable exceptional set is handled as in ReadRLLBase. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Ends.Reading
open Complex Finset Step61.Site.Fusion
set_option maxHeartbeats 1400000
variable (c : Resonance.Model)

open scoped Topology Matrix.Norms.Operator

variable {n : ℕ}

theorem cont_step (e r : ℂ) (q p : Bool) :
    Continuous (fun t : ℝ => step c e (r+t) q p) := by
  apply continuous_matrix
  intro i k
  cases q <;> cases p
  · simp only [same]
    split <;> fun_prop
  · simp only [b]
    exact continuous_const
  · simp only [lower]
    exact continuous_const
  · simp only [same]
    split <;> fun_prop

theorem cont_extra (e r : ℂ) {F : ℝ → Amps c n} (hf : Continuous F) :
    Continuous (fun t : ℝ => extra c e (r+t) (F t)) := by
  refine continuous_pi fun q => continuous_pi fun i => continuous_finsetSum _ fun p _ => ?_
  exact (cont_step c e r q p).mul ((continuous_apply i).comp ((continuous_apply p).comp hf))

theorem cont_physical (w : ℂ) {F : ℝ → Amps c n} (hf : Continuous F) :
    Continuous (fun t : ℝ => physical c (w+t) (F t)) := by
  refine continuous_pi fun q => continuous_pi fun i => continuous_finsetSum _ fun p _ =>
    continuous_finsetSum _ fun j _ => ?_
  exact (Spin.L_continuous continuous_const (continuous_const.add continuous_ofReal)
    (i,q) (j,p)).smul ((continuous_apply j).comp ((continuous_apply p).comp hf))

theorem cont_auxiliary (e v : ℂ) {F : ℝ → Amps c n} (hf : Continuous F) :
    Continuous (fun t : ℝ => auxiliary c e v (F t)) := by
  refine continuous_pi fun q => continuous_pi fun i => continuous_finsetSum _ fun j _ => ?_
  exact continuous_const.mul ((continuous_apply j).comp ((continuous_apply q).comp hf))

theorem high_exchange (e v r w : ℂ) (f : Amps c n) (h : r-w = v+((n:ℂ)-1)*c.eta 0) :
    auxiliary c e v (extra c e r (physical c w f)) =
    physical c w (extra c e r (auxiliary c e v f)) := by
  let bad := fun k : ℕ => -(w+k*c.eta 0).re
  have he : Set.EqOn
      (fun t : ℝ => auxiliary c e v (extra c e (r+t) (physical c (w+t) f)))
      (fun t : ℝ => physical c (w+t) (extra c e (r+t) (auxiliary c e v f)))
      (Set.range bad)ᶜ := by
    intro t ht
    refine exchange_regular c e v _ _ _ ?_ ?_
    · rw [add_sub_add_right_eq_sub,h]
    intro k
    apply sinh_off
    rw [add_right_comm,add_re,ofReal_re]
    intro hz
    exact ht ⟨k,neg_eq_of_add_eq_zero_right hz⟩
  have hh := he.closure
    (cont_auxiliary c e v (cont_extra c e r (cont_physical c w continuous_const)))
    (cont_physical c w (cont_extra c e r continuous_const))
    ((Set.countable_range bad).dense_compl ℝ 0)
  simpa only [ofReal_zero,add_zero] using hh

/-- Coefficient at outgoing physical spin q and symmetric height i,
incoming physical spin t and symmetric height k. The remaining row and
column are the outgoing and incoming heights of E. -/
theorem high_exchange_entry (e v r w : ℂ) (i k : Fin (n+1)) (q t : Bool)
    (h : r-w = v+((n:ℂ)-1)*c.eta 0) :
    (∑ j, ∑ p : Bool, Spin.L n (c.eta 0) w (j,p) (k,t) •
        (R c e v n i j * step c e r q p)) =
    ∑ p : Bool, ∑ j, Spin.L n (c.eta 0) w (i,q) (j,p) •
        (step c e r p t * R c e v n j k) := by
  let f : Amps c n := fun b l => if b=t then (if l=k then 1 else 0) else 0
  have hl (p : Bool) (j : Fin (n+1)) :
      physical c w f p j = Spin.L n (c.eta 0) w (j,p) (k,t) • (1 : Mat c.s) := by
    simp [physical,f,smul_ite]
  have hr (p : Bool) (j : Fin (n+1)) :
      extra c e r (auxiliary c e v f) p j = step c e r p t * R c e v n j k := by
    simp [extra,auxiliary,f,mul_ite]
  have hh := congrFun (congrFun (high_exchange c e v r w f h) q) i
  refine Eq.trans ?_ (hh.trans ?_)
  · simp only [auxiliary,extra,hl,Finset.mul_sum,mul_smul_comm,mul_one]
  · simp only [physical,hr]


/-- The shared block index is the symmetric auxiliary height followed
by the physical spin. Each block acts on E. -/
abbrev HighMatrix (l : ℕ) := Matrix (Spin.State l) (Spin.State l) (Mat c.s)

def highR (l : ℕ) (e v : ℂ) : HighMatrix c l :=
  Matrix.of fun i j => if i.2 = j.2 then R c e v l i.1 j.1 else 0

def highE (l : ℕ) (e r : ℂ) : HighMatrix c l :=
  Matrix.of fun i j => if i.1 = j.1 then step c e r i.2 j.2 else 0

def highL (l : ℕ) (w : ℂ) : HighMatrix c l :=
  Matrix.of fun i j => Spin.L l (c.eta 0) w i j • (1 : Mat c.s)

theorem highRE (e v r : ℂ) (i j : Fin (n+1)) (q p : Bool) :
    (highR c n e v * highE c n e r) (i,q) (j,p) =
    R c e v n i j * step c e r q p := by
  simp [highR,highE,Matrix.mul_apply,Fintype.sum_prod_type,ite_mul,mul_ite]

theorem highER (e v r : ℂ) (i j : Fin (n+1)) (q p : Bool) :
    (highE c n e r * highR c n e v) (i,q) (j,p) =
    step c e r q p * R c e v n i j := by
  simp [highR,highE,Matrix.mul_apply,Fintype.sum_prod_type,ite_mul,mul_ite]

theorem high_rll (l : ℕ) (e v r w : ℂ) (h : r-w = v+((l:ℂ)-1)*c.eta 0) :
    highR c l e v * highE c l e r * highL c l w =
    highL c l w * highE c l e r * highR c l e v := by
  rw [Matrix.mul_assoc (highL c l w)]
  apply Matrix.ext
  rintro ⟨i,q⟩ ⟨k,t⟩
  conv_rhs => rw [Matrix.mul_apply]
  rw [Matrix.mul_apply]
  simp only [Fintype.sum_prod_type,highRE,highER,highL,Matrix.of_apply,mul_smul_comm,
    smul_mul_assoc,mul_one,one_mul]
  conv_rhs => rw [Finset.sum_comm]
  exact high_exchange_entry c e v r w i k q t h

#print axioms high_rll
#print axioms high_exchange
#print axioms high_exchange_entry
end XXZ.StringsIX.Highest.Ends.Reading
end
