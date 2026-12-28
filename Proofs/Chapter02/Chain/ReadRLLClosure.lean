import ReadRLLBase

/-! The restriction is determined by representatives of the second spin
space. We prove the intertwining with the inclusion together with RLL, so
that the formula for the entries is justified also at exceptional arguments. -/
noncomputable section
namespace XXZ.Reading.RLL
open Matrix Complex Finset
open scoped Topology Matrix.Norms.Operator
open Step61.Site.Fusion Step61.Site.Fusion.Spin
open Step61.Site.Fusion.Spin.Exchange Step61.Site.Fusion.Spin.MetricForm
open AnnalsGibbs.Product
open AnnalsGibbs.Q.Generic.ABA.Limit (s s_ne s_analytic s_zero s_I)
set_option maxHeartbeats 1100000
variable {M N : ℕ} {η v w z : ℂ}

def localL (φ : ℂ → ℂ) (M : ℕ) (η v : ℂ) : Local M := Matrix.of fun q r =>
  φ (v + ((M-depth q : ℕ) : ℂ)*η) * (if q=r then 1 else 0) +
  φ (depth q*η) * (if opposite q=r then 1 else 0)

def fullProduct (φ : ℂ → ℂ) (M N : ℕ) (η r : ℂ) : Whole M N :=
  ordered (fun j => localL φ M η (descending η r j)) (List.ofFn id).reverse

def entries (W : Whole M N) : PairMatrix M N := Matrix.of fun q p =>
  (W *ᵥ embed (Pi.single p 1)) (q.1,representative q.2)

theorem entries_eq {W : Whole M N} {R : PairMatrix M N} (h : Restricts W R) :
    entries W = R := by
  ext q p
  rw [entries, Matrix.of_apply, h, mulVec_single_one]
  simp [embed]

def Intertwines (W : Whole M N) (A : Local M) (B : Local N) : Prop :=
  Restricts W (entries W) ∧
    liftR (entries W) * liftA N A * liftB M B =
      liftB M B * liftA N A * liftR (entries W)

variable {X : Type} [TopologicalSpace X]

theorem continuous_ordered {T : X → Fin N → Local M} (ht : ∀ i, Continuous fun x => T x i)
    (l : List (Fin N)) : Continuous fun x => ordered (T x) l := by
  induction l with
  | nil => exact continuous_const
  | cons i l ih =>
    simp only [ordered]
    refine Continuous.mul ?_ ih
    apply continuous_matrix
    intro q u
    simp only [atBit, Matrix.of_apply]
    apply continuous_finsetSum
    intro p _
    split
    · exact (ht i).matrix_elem _ _
    · exact continuous_const

theorem continuous_entries {W : X → Whole M N} (hw : Continuous W) :
    Continuous fun x => entries (W x) := by
  apply continuous_matrix
  intro q p
  simp only [entries, Matrix.of_apply, Matrix.mulVec, dotProduct]
  exact continuous_finsetSum _ fun _ _ => (hw.matrix_elem _ _).mul continuous_const

theorem Intertwines.extend {W : X → Whole M N} {A : X → Local M} {B : X → Local N}
    (hw : Continuous W) (ha : Continuous A) (hb : Continuous B)
    {D : Set X} (hd : Dense D) (h : ∀ x ∈ D, Intertwines (W x) (A x) (B x)) (x : X) :
    Intertwines (W x) (A x) (B x) := by
  have hr := continuous_entries hw
  constructor
  · intro F
    funext q
    have he : Set.EqOn (fun x => (W x *ᵥ embed F) q)
        (fun x => embed (entries (W x) *ᵥ F) q) D :=
      fun t ht => congrFun ((h t ht).1 F) q
    exact he.closure
      (continuous_finsetSum _ fun _ _ => (hw.matrix_elem _ _).mul continuous_const)
      (continuous_finsetSum _ fun _ _ => (hr.matrix_elem _ _).mul continuous_const)
      (hd x)
  · have he : Set.EqOn (fun x => liftR (entries (W x)) * liftA N (A x) * liftB M (B x))
        (fun x => liftB M (B x) * liftA N (A x) * liftR (entries (W x))) D :=
      fun t ht => (h t ht).2
    have hr' := continuous_liftR hr
    have ha' := continuous_liftA N ha
    have hb' := continuous_liftB M hb
    exact he.closure ((hr'.mul ha').mul hb') ((hb'.mul ha').mul hr') (hd x)

theorem ordered_scale (T : Fin N → Local M) (c : ℂ) (l : List (Fin N)) :
    ordered (fun i => c • T i) l = c ^ l.length • ordered T l := by
  induction l with
  | nil => simp [ordered]
  | cons i l ih =>
    have hf : atBit i (c • T i) = c • atBit i (T i) := by
      ext p q
      simp [atBit, mul_ite, Finset.mul_sum]
    rw [ordered, ordered, hf, ih, smul_mul_assoc, mul_smul_comm,
      smul_smul, List.length_cons, pow_succ']

theorem liftR_scale (c : ℂ) (R : PairMatrix M N) :
    liftR (c • R) = c • liftR R := by
  ext i j
  simp [liftR,mul_ite]

theorem liftA_scale (N : ℕ) (c : ℂ) (A : Local M) :
    liftA N (c • A) = c • liftA N A := by
  ext i j
  simp [liftA,mul_ite]

theorem liftB_scale (M : ℕ) (c : ℂ) (B : Local N) :
    liftB M (c • B) = c • liftB M B := by
  ext i j
  simp [liftB,mul_ite]

#print axioms entries_eq
#print axioms continuous_ordered
#print axioms continuous_entries
#print axioms Intertwines.extend
#print axioms ordered_scale
#print axioms liftR_scale
#print axioms liftA_scale
#print axioms liftB_scale
end XXZ.Reading.RLL
end
