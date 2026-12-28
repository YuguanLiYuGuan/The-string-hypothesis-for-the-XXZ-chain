import XXZ.PhaseFourSpecialLift
import XXZ.FcSitesDense
import XXZ.PhaseThreeAngleSums

/-! A simultaneous generic auxiliary fibre labels the homogeneous
columns.  Distinctness is checked at zero and persists at one common
target.  No assumption of a reduced fibre at zero is used. -/
noncomputable section
open Polynomial Complex Filter Module
open scoped Topology
namespace XXZ.Step61.Specialize
open Step37 FcWronskian Step60.Fusion Orbit Chart Auxiliary Nearby Site
variable {n m d k : ℕ}

open Step33 Step34 UnitCount Step64.Angles Finset

def decode (d : ℕ) (z : Code n m) : ℂ[X] × ℂ[X] :=
  let x : Param n m z.1 0 := (z.2.1,z.2.2,0)
  (q0 d x, t0 d (angle d m) x)

theorem stable {l : ℕ} {x : Param n m k 0} {x' : Param n m l 0}
    {f : Limit.Point n → Param n m k 0} {g : Limit.Point n → Param n m l 0}
    (hf : Tendsto f (𝓝 0) (𝓝 x)) (hg : Tendsto g (𝓝 0) (𝓝 x'))
    (h : coeffs x ≠ coeffs x') :
    ∀ᶠ y in 𝓝 0, coeffs (f y) ≠ coeffs (g y) := by
  by_cases hk : k = l
  · subst l
    have hh : (x.1,x.2.1) ≠ (x'.1,x'.2.1) := fun he =>
      h (congrArg (fun z => (⟨k,z⟩ : Code n m)) he)
    let F : Param n m k 0 → (Fin (n-k*m) → ℂ) × Values k 0 := fun z => (z.1,z.2.1)
    have hc : Continuous F := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
    filter_upwards [(((hc.tendsto x).comp hf).sub ((hc.tendsto x').comp hg)).eventually_ne
      (sub_ne_zero.mpr ((show F x ≠ F x' from hh)))] with y hy
    intro he
    exact hy (sub_eq_zero.mpr (eq_of_heq (Sigma.mk.inj he).2))
  · exact Eventually.of_forall fun _ he => hk (Sigma.mk.inj he).1

theorem model_card {y : Limit.Point n} (h : Counts m d y)
    [Fintype (Glue.Label m d 0 y)] :
    Fintype.card (Glue.Label m d 0 y) = Fintype.card (Word n) := by
  have h₀ := h.triangular 0 (Nat.zero_le _)
  rw [PhaseThreeCount.extend_row] at h₀
  have hc := h.sum_model 0 (fun _ => 1)
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at hc
  rw [sector_card]
  simp only [zero_mul,tsub_zero] at h₀
  have hr : (Fintype.card (Glue.Label m d 0 y) : ℤ) = (↑((2*n).choose n):ℤ) := by
    rw [hc,←h₀,Nat.cast_sum]
    exact sum_congr rfl fun i _ => by rw [Nat.cast_mul,mul_comm]
  exact_mod_cast hr

theorem model_sum {y : Limit.Point n} (h : Counts m d y)
    [Fintype (Glue.Label m d 0 y)] :
    ∑ b : Glue.Label m d 0 y, (b.1.val : ℤ) = U n m :=
  (h.sum_model 0 fun k => k).trans h.rows.first_moment

theorem count_near (hm : 2 ≤ m) (hd : d.Coprime m)
    {f : Limit.Point n → Prop} (hf : ∀ᶠ y in 𝓝 0, f y) :
    ∃ y, Counts m d y ∧ f y := by
  obtain ⟨p,hp,h⟩ := general_count n hm hd
  obtain ⟨y,hy,hy'⟩ := ((mem_closure_iff_frequently.mp (fc_dense_nonzero hp 0)).and_eventually hf).exists
  exact ⟨y,h y hy,hy'⟩

theorem labels (hm : 2 ≤ m) (hd : d.Coprime m)
    {s : Word n → ℕ} {p : ∀ i, Param n m (s i) 0} {w : ∀ i, Normal n m (s i) 0}
    (hk : ∀ i, s i*m ≤ n) (hr : ∀ i, Directions d (w i) (p i))
    (hc : ∀ i, output (w i) d (angle d m,p i) = baseOffset n)
    (hi : Function.Injective fun i => coeffs (p i)) :
    ∃ y : Limit.Point n, Counts m d y ∧ ∃ e : Word n ≃ Glue.Label m d 0 y, ∀ i, (e i).1.val = s i := by
  choose f hf he using fun i => deform hm hd (hk i) (hr i) (hc i)
  have hh : ∀ᶠ y in 𝓝 0, Function.Injective fun i => coeffs (f i y) := by
    have h' : ∀ᶠ y in 𝓝 0, ∀ i j, coeffs (f i y) = coeffs (f j y) → i=j := by
      refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
      by_cases h : i=j
      · exact Eventually.of_forall fun _ _ => h
      filter_upwards [stable (hf i) (hf j) (hi.ne h)] with y hy using fun h' => (hy h').elim
    filter_upwards [h'] with _ hx using fun {_ _} => hx _ _
  obtain ⟨y,hy,hi',ha⟩ := count_near hm hd (hh.and (eventually_all.mpr he))
  choose j hj using ha
  have hj' : Function.Injective j := by
    intro i k h
    apply hi'
    exact (hj i).symm.trans ((congrArg code h).trans (hj k))
  let _ := hy.modelType 0
  have hb := (Fintype.bijective_iff_injective_and_card j).mpr ⟨hj',(model_card hy).symm⟩
  exact ⟨y,hy,Equiv.ofBijective j hb,fun i => congrArg (fun z : Code n m => z.1) (hj i)⟩

end XXZ.Step61.Specialize

