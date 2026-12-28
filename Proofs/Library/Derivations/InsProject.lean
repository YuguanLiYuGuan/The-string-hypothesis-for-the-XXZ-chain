import AFUFamily

/-! Two rank-one projections. The first acts on the input segment.
The second is placed exactly k sites after a differentiated site. -/
set_option maxHeartbeats 1400000
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps.Insertion
open XXZ.AnnalsGibbs.TBA.Bridge.Steps
open AnnalsGibbs
open Matrix Finset Product StringsIX StringsIX.Resonance StringsIX.Resonance.Model
open Step61.Site.Fusion.Spin.Pass (Bits words)
open Gibbs Gibbs.Centered Gibbs.Bond Gibbs.Centered.Cluster
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator
open StringsIX.Resonance.Opp (Both Aux diffF diffF_preserves atLength atLength_succ firstF prependId transport)
open AxPass

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Letter → ℂ → Matrix ι ι ℂ} {e f : ι → ℂ}
    {n k m : ℕ} {b w Δ B K δ : ℝ}

theorem project_pass (hl : Laws H e f) (k t : ℕ) (i j : ι) :
    passR H (k+t) false 0 i j - e i • join false (rowR H f k j) (1:Physical t) =
      ∑ a, join false (resR H e f k a j) (passR H t false 0 i a) := by
  have hs : e i • join false (rowR H f k j) (1:Physical t) =
      join false (rowR H f k j) (e i • (1:Physical t)) := by
    ext x y
    simp only [join,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  rw [passR_add,hs,← pass_unit hl t false i]
  ext x y
  simp only [join,Matrix.of_apply,Matrix.sub_apply,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  simp only [resR,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  ring

def headCol (H : Letter → ℂ → Matrix ι ι ℂ) (e : ι → ℂ) (n : ℕ) (i : ι) : Physical (n+1) :=
  transport (Nat.add_comm 1 n) (∑ j, join false (colR H e 1 j) (passR H n false 0 i j))

theorem col_step (hl : Laws H e f) (n : ℕ) (i : ι) :
    colR H e (n+1) i = prependId (colR H e n i) + headCol H e n i := by
  have h := colC_add hl 0 1 n i
  simp only [colC_zero] at h
  have hc {a c : ℕ} (ha : a=c) : transport ha (colR H e a i) = colR H e c i := by subst c; rfl
  have ha {a c : ℕ} (he : a=c) (X Y : Physical a) :
      transport he (X+Y) = transport he X + transport he Y := by subst c; rfl
  rw [← hc (Nat.add_comm 1 n), h, ha]
  exact add_comm _ _

theorem nil_left (X : Physical n) : cat (empty 0) (pack X) = pack X := by
  change pack (join false (1:Physical 0) X) = _
  refine pack_ext (Nat.zero_add n) ?_
  intro x y
  have ho (x y : Bits 0) : (1:Physical 0) x y = 1 := by
    rw [Subsingleton.elim x y,Matrix.one_apply_eq]
  simp only [join,Matrix.of_apply,last_part,Bool.false_eq_true,ite_false,Nat.add_zero,ho,one_mul]

theorem pack_first (F : (k : ℕ) → Physical (k+1)) (k t : ℕ) :
    pack (firstF F (k+t) ⟨k, by omega⟩) = cat (pack (F k)) (empty t) := by
  rw [firstF]
  change pack (Cluster.attach false (n := k+t+1) (k := k) ⟨0,by omega⟩ (F k)) = _
  rw [pack_attach]
  change cat (cat (empty 0) (pack (F k))) (empty (k+t+1-(0+k+1))) = _
  rw [nil_left, show k+t+1-(0+k+1)=t by omega]

theorem unpack {A Y : Physical n} (h : pack A = pack Y) : A=Y :=
  eq_of_heq (Sigma.mk.inj_iff.mp h).2

theorem first_response (k t : ℕ) :
    firstF (respR H e f) (k+t) ⟨k, by omega⟩ =
    transport (Nat.add_comm 1 (k+t)) (∑ j, join false (colR H e 1 j)
      (join false (rowR H f k j) (1:Physical t))) := by
  have eq : (∑ j, join false (colR H e 1 j) (join false (rowR H f k j) (1:Physical t))) =
      transport (Nat.add_assoc 1 k t)
        (join false (∑ j, join false (colR H e 1 j) (rowR H f k j)) (1:Physical t)) := by
    have h {a c : ℕ} (p : a=c) (X : ι → Physical a) :
        transport p (∑ j, X j) = ∑ j, transport p (X j) := by subst c; rfl
    have e1 (X : ι → Physical (1+k)) : join false (∑ j, X j) (1:Physical t) =
        ∑ j, join false (X j) (1:Physical t) := by
      ext x y
      simp only [join,Matrix.of_apply,Matrix.sum_apply,Finset.sum_mul]
    rw [e1,h]
    refine sum_congr rfl fun j _ => ?_
    apply unpack
    unfold transport
    rw [pack_cast]
    exact (cat_assoc (pack (colR H e 1 j)) (pack (rowR H f k j)) (empty t)).symm
  rw [eq]
  suffices hp : pack (firstF (respR H e f) (k+t) ⟨k,by omega⟩) =
      pack (transport (Nat.add_comm 1 (k+t)) (transport (Nat.add_assoc 1 k t)
        (join false (∑ j, join false (colR H e 1 j) (rowR H f k j)) (1:Physical t)))) from
    eq_of_heq (Sigma.mk.inj_iff.mp hp).2
  rw [pack_first,respR]
  unfold transport
  rw [pack_cast,pack_cast,pack_cast]
  rfl

variable [Nonempty ι]
def projCost (ι : Type) [Fintype ι] (B K : ℝ) :=
  AxPass.card ι * (Real.sqrt K*B*(AxPass.card ι * (Real.sqrt K*B*B)))

theorem second_projection (h : CapsR H e f b w Δ B K δ) (hl : Laws H e f) (k t : ℕ) (i : ι) :
    Both (rootAt b w Δ)
      (headCol H e (k+t) i - e i • firstF (respR H e f) (k+t) ⟨k,by omega⟩)
      (projCost ι B K * Real.exp (-δ*k)) := by
  have hs {a c : ℕ} (he : a=c) (X Y : Physical a) :
      transport he X - e i • transport he Y = transport he (X - e i • Y) := by subst c; rfl
  rw [headCol,first_response,hs,Finset.smul_sum,← Finset.sum_sub_distrib]
  have eq (j : ι) : join false (colR H e 1 j) (passR H (k+t) false 0 i j) -
      e i • join false (colR H e 1 j) (join false (rowR H f k j) (1:Physical t)) =
      join false (colR H e 1 j) (∑ a, join false (resR H e f k a j) (passR H t false 0 i a)) := by
    rw [← project_pass hl]
    ext x y
    simp only [join,Matrix.of_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  simp_rw [eq]
  have hk := h.kg.le
  refine (Both.cast (Both.sum fun j => (Both.of_norm (h.firstCol j)).attach
    (Both.sum fun a => (h.res k a j).attach (Both.of_norm (h.norm t i a)) hk h.cut)
    hk h.cut) _).le (le_of_eq ?_)
  unfold projCost AxPass.card
  ring

#print axioms project_pass
#print axioms col_step
#print axioms first_response
#print axioms second_projection
end XXZ.AnnalsGibbs.TBA.Bridge.Steps.Insertion
end

