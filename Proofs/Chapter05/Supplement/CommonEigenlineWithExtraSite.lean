import AFVProjection
import AFVOrder
import StringsIX.SourceIXEnds

/-! Transfer of the projected trace to the order and normalization of
thermal/12_endpoints.tex.  Both the height scaling and the normalization
are independent of the number of columns in the trace. -/
noncomputable section
namespace XXZ.StringsIX.Highest
open AnnalsGibbs.Distinct.ColumnTrace Ends Join Filter Matrix Complex
open scoped Topology
set_option maxHeartbeats 1500000
variable {c : Resonance.Model} {z : ℝ} {n : ℕ}

theorem Branch.extraFirst_line (v : Branch c z n) :
    ∀ᶠ p in 𝓝 0, ∀ m t,
      let a := raw c p.1 (t+Exchange.offset c p.1) (along c p.2 t) (v.line p)
        (distinguished c n) z m
      (fun i => extraFirst c p.1 (t+Exchange.offset c p.1) (along c p.2 t)
        (heightScale c z (v.line p)) i z m) = a • heightScale c z (v.line p) := by
  filter_upwards [raw_line v] with p h m t
  exact extraFirst_eigen c _ _ _ _ _ _ _ (funext (h m t))

local notation "SquareN" => Matrix (Space c n) (Space c n) ℂ

def heightMatrix (c : Resonance.Model) (z : ℝ) (n : ℕ) : Matrix (Space c n) (Space c n) ℂ :=
  Matrix.diagonal fun i => exp (z:ℂ)^i.1.val

def changeHeight (z : ℝ) (M : SquareN) : SquareN :=
  heightMatrix c z n * M * heightMatrix c (-z) n

theorem height_cancel (c : Resonance.Model) (z : ℝ) (n : ℕ) :
    heightMatrix c z n * heightMatrix c (-z) n = 1 := by
  rw [heightMatrix,heightMatrix,Matrix.diagonal_mul_diagonal]
  have h : (fun i : Space c n => exp (z:ℂ)^i.1.val * exp ((-z:ℝ):ℂ)^i.1.val) = fun _ => (1:ℂ) := by
    funext i
    simp [exp_neg,exp_ne_zero]
  rw [h,Matrix.diagonal_one]

theorem change_mul (A B : SquareN) :
    changeHeight z (A*B) = changeHeight z A * changeHeight z B := by
  have h := height_cancel c (-z) n
  rw [neg_neg] at h
  unfold changeHeight
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (heightMatrix c (-z) n) (heightMatrix c z n),h,Matrix.one_mul]

theorem change_pow (A : SquareN) (L : ℕ) :
    changeHeight z A ^ L = changeHeight z (A ^ L) := by
  induction L with
  | zero => simp [changeHeight,height_cancel]
  | succ L ih => rw [pow_succ,ih,pow_succ,change_mul]

theorem change_trace (A : SquareN) :
    Matrix.trace (projector c n * changeHeight z A) = Matrix.trace (A * projector c n) := by
  have h : heightMatrix c (-z) n * projector c n * heightMatrix c z n = projector c n := by
    have comm : heightMatrix c (-z) n * projector c n = projector c n * heightMatrix c (-z) n := by
      simp only [heightMatrix,projector,Matrix.diagonal_mul_diagonal,mul_comm]
    have hi := height_cancel c (-z) n
    rw [neg_neg] at hi
    rw [comm,Matrix.mul_assoc,hi,Matrix.mul_one]
  rw [changeHeight,← Matrix.mul_assoc,trace_mul_comm _ (heightMatrix c (-z) n),
    ← Matrix.mul_assoc,← Matrix.mul_assoc,h,trace_mul_comm]

/-- Multiplying by this factor replaces scale(ε) by sinh(w/2). -/
def columnRatio (c : Resonance.Model) (ε : ℂ) := c.scale ε / sinh (c.w/2)

def paperColumn (c : Resonance.Model) (z : ℝ) (p : Param n) : Matrix (Space c n) (Space c n) ℂ :=
  columnRatio c p.1 • changeHeight z (columnM c z p)

theorem paperColumn_action (c : Resonance.Model) (z : ℝ) (p : Param n) (w : Vec c n) (i : Space c n)
    (hn : c.scale p.1 ≠ 0) :
    let t := -c.eta 0/2
    (paperColumn c z p *ᵥ w) i =
      extraFirst c p.1 (t+Exchange.offset c p.1) (along c p.2 t) w i z 1 /
      (sinh (c.w/2) * normPair c n) := by
  intro t
  have hv (a : ℝ) (v : Vec c n) : heightMatrix c a n *ᵥ v = heightScale c a v := by
    funext j
    rw [heightMatrix,Matrix.mulVec_diagonal]
    rfl
  have h := whole c z p 0 t (heightScale c (-z) w) i
  rw [show -2*(t+(0:ℕ)*c.eta 0)-c.eta 0 = 0 by dsimp [t]; push_cast; ring,
    Exchange.at_zero] at h
  have he := congrFun (extraFirst_similarity c p.1 (t+Exchange.offset c p.1)
    (along c p.2 t) w z 1) i
  change extraFirst _ _ _ _ _ _ _ _ = _ at he
  rw [paperColumn,changeHeight,smul_mulVec,← mulVec_mulVec,← mulVec_mulVec,
    hv,hv,column_vec,Pi.smul_apply,smul_eq_mul,he]
  simp only [heightScale,h,raw_eq,fusedVector,begin_one,dressed]
  have hw : weight z false = twist z 1 := by simp [weight,twist,Complex.ofReal_exp]
  rw [hw,columnRatio]
  have hb := c.bulk_ne
  have hp := normPair_ne c n
  field_simp

theorem Branch.paper_expansion (v : Branch c z n) (hp : c.p.Coprime c.s) (hw : c.w.im = Real.pi) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ N : ℕ, ∀ᶠ p in 𝓝 0, ∀ L : ℕ, N ≤ L →
      ∃ r : ℂ, ‖r‖ ≤ Real.exp (-(γ*L)) ∧
        Matrix.trace (projector c n * paperColumn c z p ^ L) =
          (columnRatio c p.1 * v.value p) ^ L *
          (Matrix.trace (projector c n * changeHeight z (v.projection p)) + r) := by
  obtain ⟨γ,hγ,N,h⟩ := v.projected_trace_expansion hp hw
  refine ⟨γ,hγ,N,?_⟩
  filter_upwards [h] with p he
  intro L hL
  obtain ⟨r,hr,ht⟩ := he L hL
  refine ⟨r,hr,?_⟩
  rw [paperColumn,smul_pow,change_pow,mul_smul_comm,Matrix.trace_smul,smul_eq_mul,
    change_trace,change_trace,mul_pow,mul_assoc,trace_mul_comm (v.projection p)]
  exact congrArg (_ * ·) ht

#print axioms Branch.extraFirst_line
#print axioms paperColumn_action
#print axioms Branch.paper_expansion
end XXZ.StringsIX.Highest
end
