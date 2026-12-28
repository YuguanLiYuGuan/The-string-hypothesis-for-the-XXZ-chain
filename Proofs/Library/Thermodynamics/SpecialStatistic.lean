import XXZ.PhaseFourSpecialAll

/-! A level is recovered intrinsically from the dimension of the
joint eigenspace of the transfer coefficients at the given angle. -/
noncomputable section
open Polynomial Complex Filter Module
open scoped Topology
namespace XXZ.Step61.Specialize
open Step37 FcWronskian Step60.Fusion Orbit Chart Auxiliary Nearby Site
variable {n m d k : ℕ}
open Step33 Step34 UnitCount Step64.Angles Finset
variable {O : Mat n} {H : ℂ → FcMat n}
    {A B : Word n → ℂ → ℂ[X]} {τ : Word n → ℂ → ℂ → ℂ}

open PhaseThreeCount

def multiplicity (O : Mat n) (m d : ℕ) (i : Word n) :=
  Nat.card {j // Site.values O (Site.center d m) j = Site.values O (Site.center d m) i}

def level (O : Mat n) (m d : ℕ) (i : Word n) :=
  Function.invFun Nat.centralBinom (multiplicity O m d i)

theorem sum_counts {y : Limit.Point n} {E : Type} [AddCommMonoid E] (h : Counts m d y) (r : ℕ) [f : Fintype (Glue.Label m d r y)]
    (w : ℕ → E) :
    ∑ b : Glue.Label m d r y, w b.1.val =
      ∑ k ∈ range (n/m+1), t m d y k • ((2*k).choose (k+r) • w k) := by
  classical
  let : ∀ k : Fin (n/m+1), Fintype (Limit.Solutions (Glue.system n m d k.val) y) :=
    fun k =>
      letI := (h.regular k.val (Nat.le_of_lt_succ k.isLt)).1
      Fintype.ofFinite _
  let : ∀ k : Fin (n/m+1), ∀ a : Limit.Solutions (Glue.system n m d k.val) y,
      Fintype (localFibre k.val r (Limit.segment n k.val r a.val)) :=
    fun k a => localFintype (((h.regular k.val (Nat.le_of_lt_succ k.isLt)).2 a).2 r)
  rw [Subsingleton.elim f (h.modelType r), Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_sigma]
  have hx (a : Limit.Solutions (Glue.system n m d k.val) y) :=
    local_card (r:=r) (((h.regular k.val (Nat.le_of_lt_succ k.isLt)).2 a).2 r)
  simp only [hx,sum_const,card_univ,t,
    Limit.counts,Nat.card_eq_fintype_card]

theorem statistic (h : Homogeneous n m d O H A B τ) (hn : 0 < n) (hm : 2 ≤ m)
    (hd : d.Coprime m) (hv : ∀ i, SiteVariation n m d (A i) (B i)) :
    ∃ y : Limit.Point n, Counts m d y ∧
    (∀ i, Nat.centralBinom (level O m d i) = multiplicity O m d i) ∧
    ∀ (E : Type) [AddCommMonoid E] (w : ℕ → E),
      ∑ i, w (level O m d i) =
      ∑ k ∈ range (n/m+1), t m d y k • ((2*k).choose k • w k) := by
  obtain ⟨y,hy,e,_,hc,_⟩ := direct_count h hn hm hd hv
  let _ := hy.modelType 0
  have hs : sinh (angle d m) ≠ 0 := by
    simpa using angle_regular (by omega : 0 < m) hd 1 (by omega) hm
  have he (i : Word n) : multiplicity O m d i = Nat.centralBinom (e i).1.val := by
    have hq : (fun j => Site.values O (Site.center d m) j = Site.values O (Site.center d m) i) =
        (fun j => τ j (angle d m) = τ i (angle d m)) :=
      funext fun j => propext (h.values_iff hs j i)
    unfold multiplicity
    rw [hq]
    exact hc i
  have hl (i : Word n) : level O m d i = (e i).1.val := by
    rw [level,he]
    exact Function.leftInverse_invFun Nat.centralBinom_strictMono.injective _
  refine ⟨y,hy,fun i => by rw [hl,he],?_⟩
  intro E inst w
  simp_rw [hl]
  exact (e.sum_comp (fun b => w b.1.val)).trans (sum_counts hy 0 w)

end XXZ.Step61.Specialize

