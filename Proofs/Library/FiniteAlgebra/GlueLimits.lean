import XXZ.PhaseThreeGlue
import XXZ.PhaseThreeChartSlots
import Mathlib.Data.Fintype.Pigeonhole
section
-- PhaseThreeGlueSlots

/-! Uniqueness of the H input on a finite fibre of (1). Fixing f,R
leaves affine dependence on the last coordinates. A kernel direction
would place an entire affine line in the fibre. -/
noncomputable section
open Polynomial Finset
namespace XXZ.Step61.Nearby.Glue

variable {n m k : ℕ} {z : ℂ} {L : ℂ[X]} {y : Limit.Point n}

theorem diff_shift (z : ℂ) (p b : ℕ) (H K R : ℂ[X]) (t : ℂ) :
    Limit.diffForm z p b (H + t • K) R =
      Limit.diffForm z p b H R + t • Limit.diffForm z p b K R := by
  simp only [Limit.diffForm,coeff_add,coeff_C_mul,add_mul,map_add,
    map_mul,smul_eq_C_mul,mul_sum,sum_add_distrib,mul_assoc]

private theorem var_shift (x u : Limit.Point n) (i : ℕ) (t : ℂ) :
    MvPolynomial.eval (x + t • u) (Limit.variableAt n i) =
      MvPolynomial.eval x (Limit.variableAt n i) +
        t * MvPolynomial.eval u (Limit.variableAt n i) := by
  unfold Limit.variableAt
  split <;> simp

private theorem value_shift (x u : Limit.Point n) (h : ∀ i : Limit.Id n, i.val < 2*k+(n-k*m) → u i = 0)
    (a b : ℕ) (hb : b+a ≤ 2*k+(n-k*m)) (t : ℂ) :
    Limit.monicValue b a (x + t • u) = Limit.monicValue b a x := by
  ext i
  rw [Limit.monic_coeff,Limit.monic_coeff,Limit.monicVar]
  by_cases hi : i < a
  · rw [ite_eq_left hi,var_shift,Limit.variableAt]
    split
    · rw [MvPolynomial.eval_X,MvPolynomial.eval_X,h _ (show b+i < 2*k+(n-k*m) by omega),mul_zero,add_zero]
    · simp
  rw [ite_eq_right hi]
  split <;> simp

theorem h_shift (m k : ℕ) (x u : Limit.Point n) (t : ℂ) :
    Limit.hValue m k (x + t • u) = Limit.hValue m k x + t • Limit.hValue m k u := by
  ext i
  rw [coeff_add,smul_eq_C_mul,coeff_C_mul,Limit.h_coeff,Limit.h_coeff,Limit.h_coeff,Limit.hVar]
  split
  · exact var_shift _ _ _ _
  · simp

def act (m k : ℕ) (z : ℂ) (x : Limit.Point n) (H : ℂ[X]) :=
  Limit.diffForm z (n-k*m) (2*n-(n-k*m)) H (Limit.monicValue (2*k) (n-k*m) x)

theorem eq_shift (x u : Limit.Point n) (h : ∀ i : Limit.Id n, i.val < 2*k+(n-k*m) → u i = 0)
    (t : ℂ) :
    Limit.equation z L m k (x + t • u) = Limit.equation z L m k x +
      t • act m k z x (Limit.hValue m k u) := by
  dsimp only [Limit.equation,act]
  rw [value_shift x u h _ _ le_rfl, value_shift x u h _ _ (by omega),
    h_shift,diff_shift,add_assoc]

theorem direction_zero
    (hf : Finite (Limit.Solutions (Limit.coeffs z L n m k) y))
    (x : Limit.Solutions (Limit.coeffs z L n m k) y)
    (u : Limit.Point n) (h : ∀ i : Limit.Id n, i.val < 2*k+(n-k*m) → u i = 0)
    (hu : ∀ i : Limit.Id n, (act m k z x.val (Limit.hValue m k u)).coeff i.val = 0) :
    u = 0 := by
  let f : ℂ → Limit.Solutions (Limit.coeffs z L n m k) y := fun t =>
    ⟨x.val + t • u, fun i => by
      rw [← Limit.agrees,eq_shift _ _ h,coeff_add,smul_eq_C_mul,coeff_C_mul,hu i,mul_zero,add_zero,
        Limit.agrees,x.property i]⟩
  let _ := hf
  obtain ⟨b,c,hn,he⟩ := Finite.exists_ne_map_eq_of_infinite f
  have ha : x.val + b • u = x.val + c • u := congrArg Subtype.val he
  have hz : (b-c) • u = 0 := by rw [sub_smul,add_left_cancel ha,sub_self]
  exact (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hn)

private theorem coord_eq {x x' : Limit.Point n} {a b : ℕ}
    (h : Limit.monicValue b a x = Limit.monicValue b a x')
    (i : Limit.Id n) (hi : b ≤ i.val) (hi' : i.val < b+a) : x i = x' i := by
  have he := congrArg (fun P : ℂ[X] => P.coeff (i.val-b)) h
  simpa [Limit.monic_coeff,Limit.monicVar,show i.val-b < a by omega,Limit.variableAt,
    Nat.add_sub_of_le hi,i.isLt] using he

theorem ext_solution (hf : Finite (Limit.Solutions (Limit.coeffs z L n m k) y))
    {x x' : Limit.Solutions (Limit.coeffs z L n m k) y}
    (hR : Limit.monicValue (2*k) (n-k*m) x.val = Limit.monicValue (2*k) (n-k*m) x'.val)
    (hf0 : Limit.monicValue 0 (2*k) x.val = Limit.monicValue 0 (2*k) x'.val) : x = x' := by
  have hp (i : Limit.Id n) (hi : i.val < 2*k+(n-k*m)) : (x.val-x'.val) i = 0 := by
    rw [Pi.sub_apply,sub_eq_zero]
    by_cases hj : i.val < 2*k
    · exact coord_eq hf0 i (by omega) (by omega)
    exact coord_eq hR i (by omega) hi
  apply Subtype.ext
  apply sub_eq_zero.mp
  refine direction_zero hf x' _ hp ?_
  intro i
  have he := congrArg (fun P : ℂ[X] => P.coeff i.val)
    (eq_shift (z:=z) (L:=L) x'.val _ hp 1)
  rw [one_smul,show x'.val + (x.val-x'.val) = x.val by abel,one_smul,coeff_add,Limit.agrees,Limit.agrees,
    x.property i,x'.property i] at he
  exact (add_left_cancel (he.symm.trans (add_zero _).symm))

/-- Put an arbitrary list of retained H coefficients in the last
coordinates and leave the f,R block at zero. -/
def put (n m k : ℕ) (u : Chart.Coordinates n m k) : Limit.Point n :=
  fun i => if i.val < 2*k+(n-k*m) then 0 else
    if h : i.val-(2*k+(n-k*m)) < (Limit.slots n m k).card then
      u ((Limit.slots n m k).orderIsoOfFin rfl ⟨_,h⟩)
    else 0

theorem put_low (u : Chart.Coordinates n m k) (i : Limit.Id n)
    (hi : i.val < 2*k+(n-k*m)) : put n m k u i = 0 := by simp [put,hi]

theorem put_h (hm : 0 < m) (hk : k*m ≤ n) (u : Chart.Coordinates n m k) :
    Limit.hValue m k (put n m k u) = Chart.write n m k u := by
  ext i
  rw [Limit.h_coeff,Chart.write_coeff,Limit.hVar]
  split
  next hi =>
    let e := (Limit.slots n m k).orderIsoOfFin rfl
    let j := e.symm ⟨i,hi⟩
    have hsize := Limit.slots_card hm hk
    have hj : 2*k+(n-k*m)+j.val < 2*n := by have := j.isLt;omega
    change MvPolynomial.eval _ (Limit.variableAt n (2*k+(n-k*m)+j.val)) = _
    rw [Limit.variableAt,dite_eq_left hj,MvPolynomial.eval_X]
    simp [put,e,j]
  · simp

theorem diff_injective (hm : 0 < m) (hk : k*m ≤ n)
    (hf : Finite (Limit.Solutions (Limit.coeffs z L n m k) y))
    (x : Limit.Solutions (Limit.coeffs z L n m k) y) :
    Function.Injective (fun H : Chart.Coordinates n m k =>
      Limit.diffForm z (n-k*m) (2*n-(n-k*m)) (Chart.write n m k H)
        (Limit.monicValue (2*k) (n-k*m) x.val)) := by
  intro H K he
  have h : act m k z x.val (Chart.write n m k (H-K)) = 0 := by
    have hx := diff_shift z (n-k*m) (2*n-(n-k*m)) (Chart.write n m k K)
      (Chart.write n m k (H-K)) (Limit.monicValue (2*k) (n-k*m) x.val) 1
    rw [one_smul,← map_add,show K + (H-K) = H by abel,one_smul] at hx
    exact add_left_cancel ((hx.symm.trans he).trans (add_zero _).symm)
  have hz : put n m k (H-K) = 0 := by
    refine direction_zero hf x _ (put_low _) ?_
    intro i
    rw [put_h hm hk,h,coeff_zero]
  have hd := put_h hm hk (H-K)
  rw [hz] at hd
  have hzero : Limit.hValue m k (0:Limit.Point n) = 0 := by
    ext i
    rw [Limit.h_coeff,Limit.hVar]
    split
    · dsimp only [Limit.variableAt]
      split <;> simp
    · simp
  rw [hzero] at hd
  apply sub_eq_zero.mp
  funext i
  change (H-K) i = 0
  rw [← Chart.representative_coeff (H-K)]
  change (Chart.write n m k (H-K)).coeff i.val = 0
  rw [← hd,coeff_zero]

end XXZ.Step61.Nearby.Glue
end
end
section
-- PhaseThreeGlueLimits
/-! Step 61, count §5.3. The limits are taken in the original
Q and δ T coefficients. In particular the scaled residual H does
not occur in the separation hypothesis. -/
noncomputable section
open Filter Polynomial Complex
open scoped Topology
namespace XXZ.Step61.Nearby.Glue

theorem of_limits {A : Type*} {B : ℕ → Type*}
    (N : A → (φ : ℕ → ℕ) → (∀ i, B (φ i)) → Prop)
    (produce : ∀ a, ∃ x : ∀ i, B i, ∀ φ, StrictMono φ → N a φ (fun i => x (φ i)))
    (separate : ∀ a a' φ, StrictMono φ → ∀ b, N a φ b → N a' φ b → a=a')
    (unique : ∀ a φ, StrictMono φ → ∀ b b', N a φ b → N a φ b' →
      ∀ᶠ i in atTop, b i = b' i)
    (cover : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ b : ∀ i, B (φ i),
      ∃ a ψ, StrictMono ψ ∧ N a (φ ∘ ψ) (fun i => b (ψ i))) :
    Labelling A B := by
  choose f hf using produce
  refine ⟨f,?_,?_⟩
  · intro a a' h
    by_contra bad
    obtain ⟨φ,hφ,he⟩ := extraction_of_frequently_atTop (not_eventually.mp bad)
    have he' : (fun i => f a (φ i)) = fun i => f a' (φ i) :=
      funext fun i => not_ne_iff.mp (he i)
    have h' := hf a φ hφ
    rw [he'] at h'
    exact h (separate _ _ _ hφ _ h' (hf a' φ hφ))
  intro b φ hφ
  obtain ⟨a,ψ,hψ,h⟩ := cover φ hφ (fun i => b (φ i))
  exact ⟨a,ψ,hψ,unique _ _ (hφ.comp hψ) _ _ h (hf a _ (hφ.comp hψ))⟩

open Step37 FcWronskian Step60.Fusion Orbit Auxiliary

variable {n m d r k : ℕ} {F : ℕ → Limit.Eqns n}
    {y : Limit.Point n} {η : ℕ → ℂ}

def system (n m d : ℕ) := Limit.coeffs (cosh (angle d m)) (orbitEll m d) n m
abbrev Label (m d r : ℕ) (y : Limit.Point n) := Model m r (system n m d) y

def core (m k : ℕ) (x : Limit.Point n) := Limit.monicValue (2*k) (n-k*m) x

def Near (η : ℕ → ℂ) (a : Label m d r y) (φ : ℕ → ℕ)
    (b : ∀ i, At m r y (η (φ i))) : Prop :=
  let R := core m a.1.val a.2.1.val
  let v := a.2.2.val
  Tendsto (fun i => Auxiliary.scalar (b i).val) atTop (𝓝 (Auxiliary.scalar v)) ∧
  Converges (fun i => first (b i).val) (R * (first v).comp (orbitLambda m d)) ∧
  Converges (fun i => C (δ m (η (φ i))) * secondAt (η (φ i)) (b i).val)
    (R * (Chart.centerV (n-r*m) m d R v).comp (orbitLambda m d))

theorem core_deg (m k : ℕ) (x : Limit.Point n) :
    (core m k x).Monic ∧ (core m k x).natDegree = n-k*m := Limit.monic_deg _ _ _

private theorem unique_poly {u : ℕ → ℂ[X]} {P Q : ℂ[X]}
    (h : Converges u P) (h' : Converges u Q) : P = Q := by
  ext i
  exact tendsto_nhds_unique (h.2 i) (h'.2 i)

theorem separate (hm : 0 < m) (hs : Source m d η (system n m d) y)
    (a a' : Label m d r y) (φ : ℕ → ℕ) (_hφ : StrictMono φ)
    (b : ∀ i, At m r y (η (φ i))) (h : Near η a φ b) (h' : Near η a' φ b) :
    a=a' := by
  obtain ⟨k,x,v⟩ := a
  obtain ⟨k',x',v'⟩ := a'
  have hk := Nat.le_of_lt_succ k.isLt
  have hk' := Nat.le_of_lt_succ k'.isLt
  have hr := (hs.2.1 _ hk x).1
  have hr' := (hs.2.1 _ hk' x').1
  have ha : Auxiliary.scalar v.val = Auxiliary.scalar v'.val :=
    tendsto_nhds_unique h.1 h'.1
  have hq : core m k.val x.val * (first v.val).comp (orbitLambda m d) =
      core m k'.val x'.val * (first v'.val).comp (orbitLambda m d) :=
    unique_poly h.2.1 h'.2.1
  have ht : core m k.val x.val * (Chart.centerV (n-r*m) m d (core m k.val x.val) v.val).comp
        (orbitLambda m d) = core m k'.val x'.val *
      (Chart.centerV (n-r*m) m d (core m k'.val x'.val) v'.val).comp (orbitLambda m d) :=
    unique_poly h.2.2 h'.2.2
  obtain ⟨hR,hD⟩ := core_deg m k.val x.val
  obtain ⟨hR',hD'⟩ := core_deg m k'.val x'.val
  have hZ : 0 < (orbitLambda m d).natDegree := by rw [(lambda_lead hm d).2]; exact hm
  have he := (NoOrbit.unique hZ hr hr' hR hR' (first_monic v.val).1.ne_zero
    (first_monic v'.val).1.ne_zero hq).1
  have hh : k=k' := by
    apply Fin.ext
    apply Nat.eq_of_mul_eq_mul_right hm
    have hd : n-k.val*m = n-k'.val*m := hD.symm.trans
      ((congrArg Polynomial.natDegree he).trans hD')
    have := (Nat.le_div_iff_mul_le hm).mp hk
    have := (Nat.le_div_iff_mul_le hm).mp hk'
    omega
  subst k'
  have hv := (Chart.distinct hm hR hR' hr hr' ha hq ht).2
  have hn := hk.trans (Nat.div_le_self n m)
  have hf : Limit.monicValue 0 (2*k.val) x.val = Limit.monicValue 0 (2*k.val) x'.val :=
    (Limit.center_eq hn _ v).symm.trans
      ((congrArg (fun u : Values k.val r => centerPolynomial u) hv).trans (Limit.center_eq hn _ v'))
  have hx : x=x' := ext_solution ((hs.1 0).2 _ hk).1 he hf
  subst x'
  have hv' : v=v' := Subtype.ext hv
  subst v'
  rfl

/-- The three coefficient limits supplied by the compactness argument. -/
def Raw (d : ℕ) (η : ℕ → ℂ) (m r : ℕ) (y : Limit.Point n)
    (φ : ℕ → ℕ) (b : ∀ i, At m r y (η (φ i))) (R : ℂ[X]) (v : Values k r) : Prop :=
  Tendsto (fun i => Auxiliary.scalar (b i).val) atTop (𝓝 (Auxiliary.scalar v)) ∧
  Converges (fun i => first (b i).val) (R * (first v).comp (orbitLambda m d)) ∧
  Converges (fun i => C (δ m (η (φ i))) * secondAt (η (φ i)) (b i).val)
    (R * (Chart.centerV (n-r*m) m d R v).comp (orbitLambda m d))

/-- To label a limit, it suffices to recover one solution of (1) with
the prescribed R and f. No limiting representative for H is specified. -/
def Recover (m d r : ℕ) (η : ℕ → ℂ) (y : Limit.Point n) : Prop :=
  ∀ φ : ℕ → ℕ, StrictMono φ → ∀ b : ∀ i, At m r y (η (φ i)),
    ∀ (k : ℕ) (R f : ℂ[X]) (v : localFibre k r (Limit.segment k k r (Dimension.low k f))),
      r ≤ k → k*m ≤ n → R.Monic → R.natDegree=n-k*m → NoOrbit (orbitLambda m d) R →
      f.Monic → f.natDegree=2*k → Dimension.Admissible k f → centerPolynomial v.val=f →
      IsCoprime (first v.val) (second ordinary v.val) →
      Raw d η m r y φ b R v.val →
      ∃ x : Limit.Solutions (system n m d k) y,
        core m k x.val = R ∧ Limit.monicValue 0 (2*k) x.val = f

theorem source_subseq (hs : Source m d η F y) (φ : ℕ → ℕ) :
    Source m d (η ∘ φ) F y := ⟨fun i => hs.1 (φ i), hs.2⟩

theorem realize {v : Values k r} (hr : r ≤ k)
    (x : Limit.Solutions (system n m d k) y)
    (hf : centerPolynomial v = Limit.monicValue 0 (2*k) x.val) :
    ∀ i, MvPolynomial.eval v (atCenter k r i) = Limit.segment n k r x.val i := by
  intro i
  exact (centerPolynomial_low v i).symm.trans
    ((congrArg (fun P : ℂ[X] => P.coeff (eqIndex i)) hf).trans (Limit.f_segment x.val r k i hr))

theorem cover (hm : 2 ≤ m) (hd : d.Coprime m) (hr : r ≤ n/m)
    (hη : ∀ i, 0 < (η i).re) (he : Tendsto η atTop (𝓝 (angle d m)))
    (hs : Source m d η (system n m d) y)
    (recov : Recover m d r η y)
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (b : ∀ i, At m r y (η (φ i))) :
    ∃ (a : Label m d r y) (ψ : ℕ → ℕ), StrictMono ψ ∧ Near η a (φ ∘ ψ) (fun i => b (ψ i)) := by
  have hp : 0 < m := by omega
  obtain ⟨ψ,k,R,f,v,hψ,hrk,hk,hR,hR',ho,hf,hf',had,hc,hcop,h₁,h₂,h₃⟩ :=
    compact hm hd ((Nat.le_div_iff_mul_le hp).mp hr) (fun i => hη (φ i))
      (he.comp hφ.tendsto_atTop) (source_subseq hs φ) b
  let b' := fun i => b (ψ i)
  have h : Raw d η m r y (φ ∘ ψ) b' R v.val := ⟨h₁,h₂,h₃⟩
  obtain ⟨x,hx,hf₀⟩ := recov _ (hφ.comp hψ) b' k R f v hrk hk hR hR' ho hf hf' had hc hcop h
  let k' : Fin (n/m+1) := ⟨k,Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hp).mpr hk)⟩
  let v' : localFibre k r (Limit.segment n k r x.val) :=
    ⟨v.val,hrk,realize hrk x (hc.trans hf₀.symm)⟩
  refine ⟨⟨k',x,v'⟩,ψ,hψ,?_⟩
  change Raw d η m r y (φ ∘ ψ) b' (core m k x.val) v.val
  rw [hx]
  exact h

def Produce (m d r : ℕ) (η : ℕ → ℂ) (y : Limit.Point n) : Prop :=
  ∀ a : Label m d r y, ∃ x : ∀ i, At m r y (η i),
    ∀ φ, StrictMono φ → Near η a φ (fun i => x (φ i))

def Unique (m d r : ℕ) (η : ℕ → ℂ) (y : Limit.Point n) : Prop :=
  ∀ (a : Label m d r y) (φ : ℕ → ℕ), StrictMono φ →
    ∀ b b', Near η a φ b → Near η a φ b' → ∀ᶠ i in atTop, b i=b' i

def Local (m d : ℕ) (η : ℕ → ℂ) (y : Limit.Point n) : Prop :=
  ∀ r ≤ n/m, Produce m d r η y ∧ Unique m d r η y ∧ Recover m d r η y

theorem labels (hm : 2 ≤ m) (hd : d.Coprime m)
    (hη : ∀ i, 0 < (η i).re) (he : Tendsto η atTop (𝓝 (angle d m)))
    (hs : Source m d η (system n m d) y)
    (hl : Local m d η y) : Labels m η (system n m d) y := by
  intro r hr
  obtain ⟨hp,hu,hc⟩ := hl r hr
  exact of_limits (Near η) hp (separate (by omega) hs) hu (cover hm hd hr hη he hs hc)

theorem common_source (n : ℕ) (hm : 2 ≤ m) (hd : d.Coprime m)
    (hη : ∀ i, 0 < (η i).re) (he : Tendsto η atTop (𝓝 (angle d m))) :
    ∃ y : Limit.Point n, Source m d η (system n m d) y ∧
      (Local m d η y → Labels m η (system n m d) y ∧
        PhaseThreeCount.Rows n m (Limit.counts (system n m d) y)) := by
  obtain ⟨y,hs⟩ := source hm hd η hη (system n m d)
  refine ⟨y,hs,fun h => ?_⟩
  have hl := labels hm hd hη he hs h
  exact ⟨hl,rows (by omega) hη hs hl⟩

end XXZ.Step61.Nearby.Glue
end
end
