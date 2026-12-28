import XXZ.PhaseFourSpecialSame
import XXZ.PhaseFourSpecialOrders

/-! Track the auxiliary solution itself, not just its level. -/
noncomputable section
open Polynomial Complex Filter Module
open scoped Topology
namespace XXZ.Step61.Specialize
open Step37 FcWronskian Step60.Fusion Orbit Chart Auxiliary Nearby Site
variable {n m d k : ℕ}
open Step33 Step34 UnitCount Step64.Angles Finset
variable {O : Mat n} {H : ℂ → FcMat n}
    {A B : Word n → ℂ → ℂ[X]} {τ : Word n → ℂ → ℂ → ℂ}

def index {y : Limit.Point n} (b : Glue.Label m d 0 y) := (b.1.val,b.2.1.val)

theorem auxiliary (hm : 2 ≤ m) (hd : d.Coprime m) (hk : k*m ≤ n)
    {w : Normal n m k 0} {p : Param n m k 0}
    (hr : Directions d w p) (hc : output w d (angle d m,p) = baseOffset n) :
    ∃ (g : Limit.Point n → Param n m k 0) (f : Limit.Point n → Limit.Point n),
      Tendsto g (𝓝 0) (𝓝 p) ∧ Solution m d (Chart.monic p.1) k f ∧
      ∀ᶠ y in 𝓝 0, ∃ j : Glue.Label m d 0 y,
        code j = coeffs (g y) ∧ index j = (k,f y) := by
  obtain ⟨U,hu,he⟩ := correction hm hd
  obtain ⟨g,hg,hge⟩ := deform_actual hm hd hk hr hc
  have h₀ := eq_of_tendsto_nhds hg
  let f := fun v => encodeInput w d U (g v)
  have h₁ : f 0 = encodeInput w d U p := congrArg (encodeInput w d U) h₀
  have ht : ∀ᶠ y in 𝓝 (0:Limit.Point n), siteMap n m k d (f y) = y := by
    filter_upwards [hge] with y hy
    rw [output_site hm hd hk (Nat.zero_le k) hu he] at hy
    exact target_inj n hy
  have ha : AnalyticAt ℂ (encodeInput w d U) p :=
    Family.encoded_at (by omega) (Nat.zero_le k) w d U analyticAt_id
  have hf : Solution m d (Chart.monic p.1) k f := by
    refine ⟨hk,(monic_degree _).2,?_,?_,ht,?_⟩
    · rw [h₁];exact (Chart.encoded (by omega) hk (Nat.zero_le k) hu w d p).1
    · change Tendsto f (𝓝 0) (𝓝 (f 0))
      rw [h₁]
      exact ha.continuousAt.tendsto.comp hg
    · rw [h₁];exact (regular hm hd hk hr hu he).2
  refine ⟨g,f,hg,hf,?_⟩
  filter_upwards [ht] with y hy
  obtain ⟨hR,hF,_⟩ := Chart.encoded (by omega) hk (Nat.zero_le k) hu w d (g y)
  have hs : k ≤ n/m := (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr hk
  have hq : ∀ i, MvPolynomial.eval (g y).2.1 (atCenter k 0 i) = Limit.segment n k 0 (f y) i := by
    intro i
    exact (centerPolynomial_low _ _).symm.trans
      ((congrArg (fun p : ℂ[X] => p.coeff (eqIndex i)) hF.symm).trans
      (Limit.f_segment (f y) 0 k i (Nat.zero_le _)))
  have hz : HasSiteValue m d k (f y) y := fun i => congrFun hy i
  refine ⟨⟨⟨k,Nat.lt_succ_of_le hs⟩,⟨f y,hz⟩,⟨(g y).2.1,Nat.zero_le _,hq⟩⟩,?_,rfl⟩
  change (⟨k,Chart.take _ (Limit.monicValue (2*k) (n-k*m) (f y)),(g y).2.1⟩ : Code n m) = _
  unfold f
  rw [hR,take_monic]
  rfl

theorem transport (hm : 2 ≤ m) (hd : d.Coprime m)
    {s : Word n → ℕ} {p : ∀ i, Param n m (s i) 0} {w : ∀ i, Normal n m (s i) 0}
    (hk : ∀ i, s i*m ≤ n) (hr : ∀ i, Directions d (w i) (p i))
    (hc : ∀ i, output (w i) d (angle d m,p i) = baseOffset n)
    (hi : Function.Injective fun i => coeffs (p i)) :
    ∃ y : Limit.Point n, Counts m d y ∧ ∃ e : Word n ≃ Glue.Label m d 0 y, 
      (∀ i, (e i).1.val = s i) ∧ ∀ i j, index (e i) = index (e j) ↔
        Chart.monic (p i).1 = Chart.monic (p j).1 := by
  choose f z hf hz he using fun i => auxiliary hm hd (hk i) (hr i) (hc i)
  have hh : ∀ᶠ y in 𝓝 0, Function.Injective fun i => coeffs (f i y) := by
    have h' : ∀ᶠ y in 𝓝 0, ∀ i j, coeffs (f i y) = coeffs (f j y) → i=j := by
      refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
      by_cases h : i=j
      · exact Eventually.of_forall fun _ _ => h
      filter_upwards [stable (hf i) (hf j) (hi.ne h)] with y hy using fun h' => (hy h').elim
    filter_upwards [h'] with _ hx using fun {_ _} => hx _ _
  have hh' := eventually_all.mpr fun i => eventually_all.mpr fun j =>
    (hz i).stable (hz j) (by omega)
  obtain ⟨y,hy,hi',hs,ha⟩ := count_near hm hd (hh.and (hh'.and (eventually_all.mpr he)))
  choose j hj hidx using ha
  have hJ : Function.Injective j := by
    intro i k h
    apply hi'
    exact (hj i).symm.trans ((congrArg code h).trans (hj k))
  let _ := hy.modelType 0
  have hb := (Fintype.bijective_iff_injective_and_card j).mpr ⟨hJ,(model_card hy).symm⟩
  refine ⟨y,hy,Equiv.ofBijective j hb,fun i => congrArg (fun z : Code n m => z.1) (hj i),?_⟩
  intro i k
  change index (j i) = index (j k) ↔ _
  rw [hidx,hidx]
  exact hs i k

end XXZ.Step61.Specialize

