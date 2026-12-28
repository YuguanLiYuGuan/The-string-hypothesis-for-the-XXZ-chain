import XXZ.PhaseThreeNearbyCompact
import XXZ.PhaseThreeCountInverse

/-! Step 61, count §5.3. Eventual separation and the subsequence
criterion give a bijection on every sufficiently late fibre. No
finiteness is assumed on the target of the general lemma. -/
noncomputable section
open Filter Finset
namespace XXZ.Step61.Nearby.Glue

section Sequences

variable {A : Type*} {B : ℕ → Type*}

def Labelling (A : Type*) (B : ℕ → Type*) : Prop :=
  ∃ f : A → ∀ i, B i,
    (∀ a a', a ≠ a' → ∀ᶠ i in atTop, f a i ≠ f a' i) ∧
    ∀ b : ∀ i, B i, ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ (a : A) (ψ : ℕ → ℕ), StrictMono ψ ∧
        ∀ᶠ i in atTop, b (φ (ψ i)) = f a (φ (ψ i))

theorem eventually_injective [Finite A] (f : A → ∀ i, B i)
    (sep : ∀ a a', a ≠ a' → ∀ᶠ i in atTop, f a i ≠ f a' i) :
    ∀ᶠ i in atTop, Function.Injective (fun a => f a i) := by
  have h : ∀ᶠ i in atTop, ∀ a a', f a i = f a' i → a=a' := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun a' => ?_
    by_cases e : a=a'
    · exact Eventually.of_forall fun _ _ => e
    exact (sep a a' e).mono fun _ hi h => (hi h).elim
  exact h.mono fun _ hi _ _ => hi _ _

theorem eventually_surjective [∀ i, Nonempty (B i)] (f : A → ∀ i, B i)
    (full : ∀ b : ∀ i, B i, ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ (a : A) (ψ : ℕ → ℕ), StrictMono ψ ∧
        ∀ᶠ i in atTop, b (φ (ψ i)) = f a (φ (ψ i))) :
    ∀ᶠ i in atTop, Function.Surjective (fun a => f a i) := by
  classical
  let P := fun i => Function.Surjective (fun a => f a i)
  have pick (i : ℕ) : ∃ b : B i, ¬ P i → ∀ a, f a i ≠ b := by
    by_cases h : P i
    · exact ⟨Classical.arbitrary _,fun h' => (h' h).elim⟩
    unfold P Function.Surjective at h
    push Not at h
    obtain ⟨b,hb⟩ := h
    exact ⟨b,fun _ => hb⟩
  choose b hb using pick
  by_contra bad
  obtain ⟨φ,hφ,hmiss⟩ := extraction_of_frequently_atTop (not_eventually.mp bad)
  obtain ⟨a,ψ,_,he⟩ := full b φ hφ
  obtain ⟨i,hi⟩ := he.exists
  exact hb _ (hmiss (ψ i)) a hi.symm

theorem Labelling.equiv [Finite A] [∀ i, Nonempty (B i)] (h : Labelling A B) :
    ∀ᶠ i in atTop, Nonempty (A ≃ B i) := by
  obtain ⟨f,sep,full⟩ := h
  filter_upwards [eventually_injective f sep,eventually_surjective f full] with i hi hs
  exact ⟨Equiv.ofBijective _ ⟨hi,hs⟩⟩

end Sequences

open Auxiliary PhaseThreeCount

variable {n m d r : ℕ} {F : ℕ → Limit.Eqns n} {y : Limit.Point n} {η : ℕ → ℂ}

abbrev Model (m r : ℕ) (F : ℕ → Limit.Eqns n) (y : Limit.Point n) :=
  Σ k : Fin (n/m+1), Σ a : Limit.Solutions (F k.val) y,
    localFibre k.val r (Limit.segment n k.val r a.val)

def Labels (m : ℕ) (η : ℕ → ℂ) (F : ℕ → Limit.Eqns n) (y : Limit.Point n) : Prop :=
  ∀ r ≤ n/m, Labelling (Model m r F y) (fun i => At m r y (η i))

theorem finite_model (hs : Source m d η F y) (r : ℕ) : Finite (Model m r F y) := by
  classical
  have hg := hs.1 0
  let : ∀ k : Fin (n/m+1), Fintype (Limit.Solutions (F k.val) y) := fun k =>
    letI := (hg.2 k.val (Nat.le_of_lt_succ k.isLt)).1
    Fintype.ofFinite _
  let : ∀ k : Fin (n/m+1), ∀ a : Limit.Solutions (F k.val) y,
      Fintype (localFibre k.val r (Limit.segment n k.val r a.val)) :=
    fun k a => localFintype (((hg.2 k.val (Nat.le_of_lt_succ k.isLt)).2 a).2 r)
  unfold Model
  infer_instance

theorem inhabited_at (hm : 0 < m) (hr : r ≤ n/m) (hη : ∀ i, 0 < (η i).re)
    (hs : Source m d η F y) (i : ℕ) : Nonempty (At m r y (η i)) := by
  obtain ⟨e⟩ := ((site_restriction (outside (hη i)) ((Nat.le_div_iff_mul_le hm).mp hr)).2
    _ ((hs.1 i).1 r hr)).1
  exact ⟨e ⟨0,Nat.choose_pos (by omega)⟩⟩

theorem branches (hm : 0 < m) (hη : ∀ i, 0 < (η i).re)
    (hs : Source m d η F y) (hl : Labels m η F y) :
    ∀ᶠ i in atTop, Limit.Branches m (fun _ => Complex.cosh (η i)) F y := by
  have e (r : Fin (n/m+1)) :
      ∀ᶠ i in atTop, Nonempty (Model m r.val F y ≃ At m r.val y (η i)) := by
    have hr := Nat.le_of_lt_succ r.isLt
    let _ := finite_model hs r.val
    let _ := inhabited_at hm hr hη hs
    exact (hl r.val hr).equiv
  filter_upwards [eventually_all.mpr e] with i hi r hr
  exact hi ⟨r,Nat.lt_succ_of_le hr⟩

theorem rows (hm : 0 < m) (hη : ∀ i, 0 < (η i).re)
    (hs : Source m d η F y) (hl : Labels m η F y) :
    Rows n m (Limit.counts F y) := by
  obtain ⟨i,hi⟩ := (branches hm hη hs hl).exists
  exact Limit.rows_at hm _ (fun _ _ => outside (hη i)) F y (hs.1 i) hi

theorem source_rows (hm : 2 ≤ m) (hd : d.Coprime m) (η : ℕ → ℂ)
    (hη : ∀ i, 0 < (η i).re) (F : ℕ → Limit.Eqns n)
    (hl : ∀ y, Source m d η F y → Labels m η F y) :
    ∃ y, Source m d η F y ∧ Rows n m (Limit.counts F y) := by
  obtain ⟨y,hs⟩ := source hm hd η hη F
  exact ⟨y,hs,rows (by omega) hη hs (hl y hs)⟩

theorem inversion (hm : 0 < m) (hη : ∀ i, 0 < (η i).re)
    (hs : Source m d η F y) (hl : Labels m η F y) (u : ℂ) :
    ∑ k ∈ range (n/m+1), (Limit.counts F y k : ℂ) * u^k =
      ((2*n).choose n : ℂ) + 2 * ∑ j ∈ range (n/m),
        ((2*n).choose (n-(j+1)*m) : ℂ) * (Polynomial.Chebyshev.T ℂ (j+1 : ℕ)).eval ((u-2)/2) := by
  simpa only [show (2:ℂ)+2*((u-2)/2)=u by ring] using
    (rows hm hη hs hl).inversion ((u-2)/2)

/-- The weighted numerical sum in (4). Identification with the order
of a Jacobian product requires the separate local order calculation. -/
theorem order_sum (hm : 0 < m) (hη : ∀ i, 0 < (η i).re)
    (hs : Source m d η F y) (hl : Labels m η F y) :
    ∑ k ∈ range (n/m+1), (Limit.counts F y k : ℤ) * ((2*k).choose k : ℤ) *
      (-((m : ℤ)-2) * k) =
        -2 * ((m : ℤ)-2) * ∑ r ∈ range (n/m+1), (r : ℤ) * ((2*n).choose (n-r*m) : ℤ) :=
  (rows hm hη hs hl).order


theorem sum_equiv (hs : Source m d η F y) {B : Type*} [Fintype B]
    (e : Model m r F y ≃ B) (w : ℕ → ℤ) :
    ∑ b : B, w (e.symm b).1.val =
      ∑ k ∈ range (n/m+1), (Limit.counts F y k : ℤ) * ((2*k).choose (k+r) : ℤ) * w k := by
  classical
  have hg := hs.1 0
  let : ∀ k : Fin (n/m+1), Fintype (Limit.Solutions (F k.val) y) := fun k =>
    letI := (hg.2 k.val (Nat.le_of_lt_succ k.isLt)).1
    Fintype.ofFinite _
  let : ∀ k : Fin (n/m+1), ∀ a : Limit.Solutions (F k.val) y,
      Fintype (localFibre k.val r (Limit.segment n k.val r a.val)) :=
    fun k a => localFintype (((hg.2 k.val (Nat.le_of_lt_succ k.isLt)).2 a).2 r)
  rw [← Equiv.sum_comp e (fun b => w (e.symm b).1.val), Fintype.sum_sigma,
    ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_sigma]
  have hx (a : Limit.Solutions (F k.val) y) :=
    local_card (r:=r) (((hg.2 k.val (Nat.le_of_lt_succ k.isLt)).2 a).2 r)
  simp only [Equiv.symm_apply_apply,hx,sum_const,card_univ,nsmul_eq_mul,
    Limit.counts,Nat.card_eq_fintype_card,mul_assoc]

/-- Formula (4) as a sum of the prescribed integers over the actual
nearby half-filled fibre, with a branch index on each point. -/
theorem order_at (hm : 0 < m) (hη : ∀ i, 0 < (η i).re)
    (hs : Source m d η F y) (hl : Labels m η F y) :
    ∀ᶠ i in atTop, ∃ (e : Model m 0 F y ≃ At m 0 y (η i)) (t : Fintype (At m 0 y (η i))),
      let _ := t
      ∑ b : At m 0 y (η i), -((m : ℤ)-2) * (e.symm b).1.val =
        -2 * ((m : ℤ)-2) * ∑ r ∈ range (n/m+1), (r : ℤ) * ((2*n).choose (n-r*m) : ℤ) := by
  classical
  filter_upwards [branches hm hη hs hl] with i hb
  obtain ⟨e⟩ := hb 0 (Nat.zero_le _)
  let _ := finite_model hs 0
  let _ := Fintype.ofFinite (Model m 0 F y)
  let : Fintype (At m 0 y (η i)) := Fintype.ofEquiv (Model m 0 F y) e
  refine ⟨e,inferInstance,?_⟩
  exact (sum_equiv hs (r:=0) e (fun k => -((m:ℤ)-2) * k)).trans (order_sum hm hη hs hl)

end XXZ.Step61.Nearby.Glue
