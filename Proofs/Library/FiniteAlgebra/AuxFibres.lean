import XXZ.PhaseThreeAuxEval
import XXZ.PhaseThreeCountFibre

/-! Step 61, count (2), (5), (10) and (11). Remove the two numerical
degree assumptions from Fibres. The identification of the branches by
the limiting coordinate changes is a different input. -/
noncomputable section
open MvPolynomial
namespace XXZ.Step61.Auxiliary
open Step37 PhaseThreeCount

abbrev Var (n a : ℕ) := Idx (n-a) (n+a)
abbrev Values (n a : ℕ) := Var n a → ℂ
abbrev Polys (n a : ℕ) := MvPolynomial (Var n a) ℂ

def atSite (z : ℂ) (n a : ℕ) := @site (n-a) (n+a) (prodK z) (diffK z)
def atCenter (k r : ℕ) := @center (k-r) (k+r)

def Off (z : ℂ) := ∃ k l : ℂ, 2*z = k+l ∧ k*l = 1 ∧ k ≠ l ∧
  ∀ m : ℕ, 0 < m → k^m ≠ l^m

theorem Off.card {z : ℂ} (hz : Off z) (n a : ℕ) (ha : a ≤ n) :
    WeightedMap.General (atSite z n a) ((2*n).choose (n-a)) := by
  obtain ⟨k,l,h,h',hne,hpow⟩ := hz
  have eq := (q_general (show n-a ≤ n+a by omega) h h' hne hpow).2
  rw [show n-a+(n+a) = 2*n by omega] at eq
  exact eq

abbrev Fibre {n a : ℕ} (f : Var n a → Polys n a) (y : Values n a) :=
  {x : Values n a // ∀ i, eval x (f i) = y i}

def restriction {n a : ℕ} (f : Var n a → Polys n a) (N : ℕ)
    (b : Polys n a) : Prop :=
  b ≠ 0 ∧ ∀ y : Values n a, eval y b ≠ 0 →
    Nonempty (Fin N ≃ Fibre f y) ∧
    ∀ x : Values n a, (∀ i, eval x (f i) = y i) →
      Function.Bijective (fderiv ℂ (fun z i => eval z (f i)) x)

def badSite (z : ℂ) (n a : ℕ) : Polys n a := by
  classical
  exact if h : Off z ∧ a ≤ n then (h.1.card n a h.2).choose else 1

def badCenter (k r : ℕ) : Polys k r := by
  classical
  exact if h : r ≤ k then (center_count h).choose else 1

theorem site_restriction {z : ℂ} {n a : ℕ} (hz : Off z) (ha : a ≤ n) :
    restriction (atSite z n a) ((2*n).choose (n-a)) (badSite z n a) := by
  rw [badSite,dif_pos ⟨hz,ha⟩]
  exact (hz.card n a ha).choose_spec

theorem center_restriction {k r : ℕ} (hr : r ≤ k) :
    restriction (atCenter k r) ((2*k).choose (k-r)) (badCenter k r) := by
  rw [badCenter,dif_pos hr]
  exact (center_count hr).choose_spec

def localFibre (k r : ℕ) (y : Values k r) :=
  {x : Values k r // r ≤ k ∧ ∀ i, eval x (atCenter k r i) = y i}

theorem local_card {k r : ℕ} {y : Values k r} [Fintype (localFibre k r y)]
    (h : r ≤ k → eval y (badCenter k r) ≠ 0) :
    Fintype.card (localFibre k r y) = (2*k).choose (k+r) := by
  by_cases he : r ≤ k
  · obtain ⟨e⟩ := ((center_restriction he).2 y (h he)).1
    let g : localFibre k r y ≃ Fibre (atCenter k r) y :=
      ⟨fun x => ⟨x.1,x.2.2⟩, fun x => ⟨x.1,he,x.2⟩,fun _ => rfl,fun _ => rfl⟩
    rw [choose_plus k r he, Fintype.card_congr (g.trans e.symm),Fintype.card_fin]
  have : IsEmpty (localFibre k r y) := ⟨fun x => he x.2.1⟩
  rw [Nat.choose_eq_zero_of_lt (by omega), Fintype.card_eq_zero]

/-- The targets C and f of (5) and (10) may be written in their
natural output coordinates. There is no input about either cardinality.
Finiteness is explicit to allow the same finite types in the pole formula. -/
def from_equations {n s : ℕ} (hs : 0 < s) (z : ℕ → ℂ)
    (hz : ∀ r ≤ n/s, Off (z r)) (A : ℕ → Type) [∀ k, Fintype (A k)]
    (C : (r : ℕ) → Values n (r*s))
    (f : (r k : ℕ) → A k → Values k r)
    (hC : ∀ r ≤ n/s, eval (C r) (badSite (z r) n (r*s)) ≠ 0)
    (hf : ∀ r ≤ n/s, ∀ k ≤ n/s, ∀ a : A k, r ≤ k →
      eval (f r k a) (badCenter k r) ≠ 0)
    [∀ r, Fintype (Fibre (atSite (z r) n (r*s)) (C r))]
    [∀ r k a, Fintype (localFibre k r (f r k a))]
    (idx : ∀ r, r ≤ n/s →
      (Σ k : Fin (n/s+1), Σ a : A k.val, localFibre k.val r (f r k.val a)) ≃
        Fibre (atSite (z r) n (r*s)) (C r)) :
    Fibres n s where
  solution := A
  branch r := Fibre (atSite (z r) n (r*s)) (C r)
  aux r k a := localFibre k r (f r k a)
  index := idx
  degree r hr := by
    obtain ⟨e⟩ := ((site_restriction (hz r hr) ((Nat.le_div_iff_mul_le hs).mp hr)).2
      (C r) (hC r hr)).1
    exact (Fintype.card_congr e.symm).trans (Fintype.card_fin _)
  localDegree r hr k hk a := local_card (hf r hr k hk a)

end XXZ.Step61.Auxiliary

