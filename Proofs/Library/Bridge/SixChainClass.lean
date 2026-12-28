import Bridge.SixState
import Bridge.LinesAxisLaw
import Bridge.LinesLaw

/-!
The chains of the statement files as chains with fixed boundary terms.

For a sequence of sectors M_L with M_L/L → ν the boundary terms of the transformed convention (01_statement.tex, l. 28-39) depend
on L only through the parity of L and the direction of the spin reversal, if the twist is counted modulo 2π.  Hence the lengths
fall into four classes, and in each class the vectors and the roots of the statement files can be completed to a family for all
lengths with the same boundary terms.

* `Rules`: the joint eigenbases and Baxter polynomials that are admitted; `ruleZ` for |Δ| ≥ 1, `rulePlane` for |Δ| < 1.
* `Chains`: joint eigenbases with their roots for all lengths, fixed boundary terms and sectors m_L ≤ L with m_L/L → ν.
* `classes`: the law of the roots under `JointBasis.sector` is, at every length, the law of the roots of one of four `Chains`.
-/

set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal ComplexConjugate Matrix

namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Main Lines LinesAxis
open Inversion.Reorder.Fusion.Selection (Frame Values Coeff)

/-- The roots of a sample: their number and the roots, those at the ends included. -/
abbrev RootList (R : Regime) := Σ k : ℕ, Fin k → ℂ ⊕ R.E

/-- A rule that admits, for all boundary terms d and in all sectors, joint eigenbases V of the transfer matrices with eigenvalue
functions f and Baxter polynomials q, where the twist counts modulo 2π.  Every admitted polynomial has a list of roots. -/
structure Rules (R : Regime) where
  Ok : Boundary → ∀ L k : ℕ, Frame L k → Values L k → Coeff L k → Prop
  exist : ∀ (d : Boundary) {L k : ℕ}, k ≤ L → ∃ (V : Frame L k) (f : Values L k) (q : Coeff L k), Ok d L k V f q
  same : ∀ {d c : Boundary} {L k : ℕ} {V : Frame L k} {f : Values L k} {q : Coeff L k}, Same d c → Ok d L k V f q → Ok c L k V f q
  list : ∀ {d : Boundary} {L k : ℕ} {V : Frame L k} {f : Values L k} {q : Coeff L k}, Ok d L k V f q → ∀ i,
    ∃ (r : Fin ((ends d.per d.fst d.snd).r * k) → ℂ ⊕ R.E) (C : ℂ), C ≠ 0 ∧
      ∀ x, Bax.poly R.s R.c (q i) (ends d.per d.fst d.snd) x = C * R.Q r x

section Rule
variable {R : Regime} {J h' Δ : ℝ} {neg : Bool} {e : Boundary} {n : ℕ}

/-- For every M ≤ L the vectors ψ_i with M_i = M, transformed to min(M, L-M) down spins, and polynomials with the roots r_i are
admitted by the rule. -/
def Rules.Admits (K : Rules R) (B : JointBasis J h' (turn neg Δ) e n) (r : ∀ i, Fin (e.r * B.minority i) → ℂ ⊕ R.E) : Prop :=
  ∀ M ≤ n+2, ∃ (σ : Sector (n+2) (min M (n+2-M)) ≃ {i // B.M i = M}) (V : Frame (n+2) (min M (n+2-M)))
    (f : Values (n+2) (min M (n+2-M))) (q : Coeff (n+2) (min M (n+2-M))),
    K.Ok ((e.conv J neg fun _ => M).at (n+2)) (n+2) (min M (n+2-M)) V f q ∧
      ∀ s', V s' = restr (min M (n+2-M)) (turned neg (decide (n+2 < 2*M)) (B.ψ (σ s'))) ∧
        ∃ C : ℂ, C ≠ 0 ∧ ∀ x, Bax.poly R.s R.c (q s') (ends ((e.conv J neg fun _ => M).at (n+2)).per
          ((e.conv J neg fun _ => M).at (n+2)).fst ((e.conv J neg fun _ => M).at (n+2)).snd) x = C * R.Q (r (σ s')) x

/-- **Δ ≥ 1**: all joint eigenbases with the real Baxter polynomials of Lemma 2.1. -/
def ruleZ {z₀ : ℂ} (W : LinesAxis.Model z₀ R Δ) : Rules R where
  Ok d L k V f q := FixedZ d.per L k z₀ R.t d.fst d.snd V f q
  exist d L k _ := by
    obtain ⟨V, f, h1⟩ := exists_jointZ W.real d.per L k R.t d.fst d.snd
    obtain ⟨q, h2⟩ := h1.fixed W.real
    exact ⟨V, f, q, h2⟩
  same h h1 := fixedZ_same h h1
  list {d L k V f q} h2 i := by
    refine W.list _ fun h0 => (tq_of_equation (h2 i).2).1 (funext fun y => ?_)
    rw [eval_eqZ, W.s_eq, W.c_eq]
    exact congrFun h0 y

/-- Every joint eigenbasis with roots in the sense of `RootsZ` is admitted. -/
theorem ruleZ_admits {z₀ : ℂ} (W : LinesAxis.Model z₀ R Δ) (B : JointBasis J h' (turn neg Δ) e n)
    {r : ∀ i, Fin (e.r * B.minority i) → ℂ ⊕ R.E} (hr : RootsZ z₀ R B r) : (ruleZ W).Admits B r := fun M hM => by
  obtain ⟨σ, V, f, q, h1, h2⟩ := frame_existsZ B hr hM
  refine ⟨σ, V, f, q, h1, fun s' => ⟨(h2 s').1, ?_⟩⟩
  obtain ⟨-, C, hC, h3⟩ := h2 s'
  exact ⟨C, hC, fun x => by rw [← W.s_eq, ← W.c_eq]; exact h3 x⟩

/-- **|Δ| < 1**: the joint eigenbases and polynomials admitted by a rule of `Bridge.LinesLaw`, at irrational angles all of them
(`anyRule`) and at rational angles those of the prescription (`presetRule`). -/
def rulePlane {α : ℝ} (K : Lines.Rule (π*α)) : Rules (hyperbolic α) where
  Ok d L k V f q := K.Ok d L k V f q
  exist d L k hk := K.exist d L ⟨k, Nat.lt_succ_of_le hk⟩
  same h h1 := K.same h h1
  list {d L k V f q} h2 i := by
    obtain ⟨r, C, hC, h⟩ := Bax.roots_plane (ends d.per d.fst d.snd) (q := q i) fun h0 =>
      (K.fixed h2 i).2.1 (funext fun x => (sel_eval _ _ _ x).trans (congrFun h0 x))
    exact ⟨r, C, hC, fun x => (h x).trans (by rw [← Regime.Qplane_eq])⟩

theorem rulePlane_admits {α : ℝ} (K : Lines.Rule (π*α)) (B : JointBasis J h' (turn neg (Real.cos (π*α))) e n)
    {r : ∀ i, Fin (e.r * B.minority i) → ℂ ⊕ Bool} (hr : K.Admits B r) : (rulePlane K).Admits B r := hr
end Rule

/-! ### Chains of all lengths with fixed boundary terms -/

/-- For every length L a joint eigenbasis ψ_i of the transfer matrices in the sector N = m_L, admitted by the rule, with the roots
r_i of its Baxter polynomials; the boundary terms d do not depend on L, and m_L/L → ν. -/
structure Chains {R : Regime} (K : Rules R) (ν : ℝ) where
  d : Boundary
  m : ℕ → ℕ
  V : ∀ L, Frame L (m L)
  f : ∀ L, Values L (m L)
  q : ∀ L, Coeff L (m L)
  r : ∀ L (_ : Sector L (m L)), Fin ((ends d.per d.fst d.snd).r * m L) → ℂ ⊕ R.E
  ok : ∀ L, K.Ok d L (m L) (V L) (f L) (q L)
  le : ∀ L, m L ≤ L
  dens : Tendsto (fun L => (m L : ℝ) / L) atTop (𝓝 ν)
  root : ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ x, Bax.poly R.s R.c (q L i) (ends d.per d.fst d.snd) x = C * R.Q (r L i) x

namespace Chains
variable {R : Regime} {K : Rules R} {ν : ℝ} (C : Chains K ν)

/-- The boundary terms in the notation of the library. -/
def e : Lim.Ends := ends C.d.per C.d.fst C.d.snd

instance ne (L : ℕ) : Nonempty (Sector L (C.m L)) := Q.Generic.sector_index_nonempty (C.le L)

/-- The Gibbs law of the reduced Hamiltonian in the sector N = m_L. -/
def law (Δ b : ℝ) (L : ℕ) : Measure (Sector L (C.m L)) := gibbsD Δ C.d.per C.d.fst C.d.snd C.V b L

instance (Δ b : ℝ) (L : ℕ) : IsProbabilityMeasure (C.law Δ b L) := by unfold law; infer_instance

/-- The roots of the i-th vector at the length L. -/
def list (L : ℕ) (i : Sector L (C.m L)) : RootList R := ⟨_, C.r L i⟩

end Chains

section Classes
variable {R : Regime} {J h' Δ b ν : ℝ} {neg : Bool} {e : Boundary}

/-- The boundary terms at the length L in the notation of the library. -/
theorem toEnds_eq (d : Bdry) (L : ℕ) : d.toEnds L = ends (d.at L).per (d.at L).fst (d.at L).snd := by
  cases d with
  | periodic φ =>
    have h1 : Complex.exp (-(φ L * Complex.I)) = Q.twist (φ L) := by
      unfold Q.twist
      congr 1; ring
    simp only [Bdry.toEnds, Bdry.at, ends, Boundary.per, Boundary.fst, h1]
  | opened gm gp rev => rfl

theorem ends_same {d c : Boundary} (h : Same d c) : ends d.per d.fst d.snd = ends c.per c.fst c.snd := by
  cases d <;> cases c
  · obtain ⟨m, rfl⟩ := h
    simp only [ends, Boundary.per, Boundary.fst, twist_shift]
  · exact h.elim
  · exact h.elim
  · obtain ⟨rfl, rfl⟩ := h
    rfl

theorem list_cast {k k' : ℕ} (h : k = k') (r : Fin k → ℂ ⊕ R.E) :
    (⟨k', fun i => r (Fin.cast h.symm i)⟩ : RootList R) = ⟨k, r⟩ := by
  subst h; rfl

/-- **The roots under the laws conditioned on N = M_L.**  Let M_L ≤ L and M_L/L → ν ≤ 1/2.  There are four families of chains with
fixed boundary terms such that at every length L = n+2 one of them has the boundary terms of the transformed chain, and the law
of its roots at the parameter b is the law of the roots of the statement files under `sector` at ±b. -/
theorem classes (K : Rules R) (hJ : J ≠ 0) (B : ∀ n, JointBasis J h' (turn neg Δ) e n)
    {w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ R.E} (hw : ∀ n, K.Admits (B n) (w n)) (hν : ν ≤ 1/2) {M : ℕ → ℕ}
    (hM : ∀ n, M n ≤ n+2) (hM2 : Tendsto (fun n => (M n : ℝ) / (n+2 : ℕ)) atTop (𝓝 ν)) (z : ℝ) :
    ∃ C : Bool × Bool → Chains K ν, (∀ x, (C x).e.r = e.r) ∧
      ∀ n, ∃ x, (e.conv J neg fun _ => M n).toEnds (n+2) = (C x).e ∧ ∀ S : Set (RootList R),
        (B n).sector (turn neg b) z (M n) {i | (⟨_, w n i⟩ : RootList R) ∈ S} =
          (C x).law Δ b (n+2) {i | (C x).list (n+2) i ∈ S} := by
  classical
  let m := fewZ M
  have hm : ∀ L, m L ≤ L := fewZ_le M
  have hne : ∀ L, Nonempty (Sector L (m L)) := fun L => Q.Generic.sector_index_nonempty (hm L)
  let cls : ℕ → Bool × Bool := fun n => (decide (n+2 < 2 * M n), decide (Odd (n+2)))
  let d : Bool × Bool → Boundary := fun x => rep J neg e x.1 x.2
  have hd : ∀ n, Same ((e.conv J neg fun _ => M n).at (n+2)) (d (cls n)) := fun n => same_rep J neg (fun _ => M n) e (n+2)
  have hr0 : ∀ x, (ends (d x).per (d x).fst (d x).snd).r = e.r := fun x => by
    have h1 : (ends (d x).per (d x).fst (d x).snd).r = (d x).r := by cases d x <;> rfl
    have h2 : (d x).r = e.r := by
      obtain ⟨x1, x2⟩ := x
      cases e <;> cases neg <;> cases x1 <;> cases x2 <;> rfl
    exact h1.trans h2
  have pick : ∀ (x : Bool × Bool) (L : ℕ), ∃ (V : Frame L (m L)) (f : Values L (m L)) (q : Coeff L (m L))
      (r : Sector L (m L) → Fin ((ends (d x).per (d x).fst (d x).snd).r * m L) → ℂ ⊕ R.E),
      K.Ok (d x) L (m L) V f q ∧
      (∀ i, ∃ C : ℂ, C ≠ 0 ∧ ∀ y, Bax.poly R.s R.c (q i) (ends (d x).per (d x).fst (d x).snd) y = C * R.Q (r i) y) ∧
      ∀ n, L = n+2 → cls n = x → ∀ V' : ∀ L, Frame L (m L), V' L = V → ∀ S : Set (RootList R),
        (B n).sector (turn neg b) z (M n) {i | (⟨_, w n i⟩ : RootList R) ∈ S} =
          gibbsD Δ (d x).per (d x).fst (d x).snd V' b L {i | (⟨_, r i⟩ : RootList R) ∈ S} := by
    intro x L
    by_cases hh : ∃ n, L = n+2 ∧ cls n = x
    · obtain ⟨n, rfl, rfl⟩ := hh
      have hk : m (n+2) = min (M n) (n+2-M n) := fewZ_eq hM n
      obtain ⟨σ, V, f, q, h1, h2⟩ := hw n (M n) (hM n)
      revert σ V f q
      rw [← hk]
      intro σ V f q h1 h2
      have hc : ∀ s', e.r * (B n).minority (σ s') = (ends (d (cls n)).per (d (cls n)).fst (d (cls n)).snd).r * m (n+2) :=
        fun s' => by
          have h4 : (B n).minority (σ s') = min (M n) (n+2-M n) := by
            unfold JointBasis.minority
            rw [(σ s').2]
          rw [hr0, h4, ← hk]
      refine ⟨V, f, q, fun s' i => w n (σ s') (Fin.cast (hc s').symm i), K.same (hd n) h1, fun s' => ?_, ?_⟩
      · obtain ⟨-, C, hC, h3⟩ := h2 s'
        refine ⟨C, hC, fun y => ?_⟩
        rw [← poly_same (hd n), h3, poly_cast (hc s')]
      · intro n' hn _ V' hV S
        obtain rfl : n = n' := by omega
        rw [← law_eqZ (z := z) hJ (B n) (hM n) hk (σ := σ) (V := V') (fun s' => by rw [hV]; exact (h2 s').1) (hd n)]
        congr 1
        ext s'
        exact iff_of_eq (congrArg (· ∈ S) (list_cast (hc s') (w n (σ s'))).symm)
    · obtain ⟨V, f, q, h1⟩ := K.exist (d x) (hm L)
      choose r hr using K.list h1
      exact ⟨V, f, q, r, h1, hr, fun n a1 a2 => (hh ⟨n, a1, a2⟩).elim⟩
  choose V f q r h1 h2 h3 using pick
  let C : Bool × Bool → Chains K ν := fun x => ⟨d x, m, V x, f x, q x, r x, h1 x, hm, fewZ_limit hν hM2 hM, h2 x⟩
  refine ⟨C, hr0, fun n => ⟨cls n, ?_, fun S => ?_⟩⟩
  · rw [toEnds_eq]
    exact ends_same (hd n)
  · exact h3 (cls n) (n+2) n rfl rfl (V (cls n)) rfl S
end Classes

#print axioms ruleZ_admits
#print axioms rulePlane_admits
#print axioms classes
end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
