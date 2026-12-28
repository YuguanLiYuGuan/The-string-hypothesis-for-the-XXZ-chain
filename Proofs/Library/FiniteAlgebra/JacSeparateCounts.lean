import XXZ.PhaseThreeJacSeparate
import XXZ.PhaseThreeUnitCount

/-! Step 61 count §§5.3–6. The two scaled coordinate vectors
already differ at the exceptional angle. The argument of
Nearby.Glue.separate can therefore use only the no-orbit and
finite-fibre properties at y. No regularity assumptions along
an auxiliary sequence of targets are needed. -/
noncomputable section
open Polynomial Complex Filter
open scoped Topology
namespace XXZ.Step61.Chart.Jac
open Step37 FcWronskian Step60.Fusion Orbit Auxiliary Nearby
variable {n m k d : ℕ} {y : Limit.Point n}

theorem scaled_origin (hm : 0 < m) (hk : k*m ≤ n) (w : Normal n m k 0)
    (a : ℂ → Param n m k 0) (d : ℕ) :
    first (scaled w d a (angle d m)) = q0 d (a (angle d m)) ∧
    Nearby.secondAt (angle d m) (scaled w d a (angle d m)) =
      t0 d (angle d m) (a (angle d m)) := by
  let x := a (angle d m)
  obtain ⟨hq,hq'⟩ := qdata hm hk (Nat.zero_le k) x d
  obtain ⟨ht,ht',-⟩ := tdata hm hk (Nat.zero_le k) x d (angle d m)
  have he : scaled w d a (angle d m) = coord (n-0) (n+0) (Auxiliary.scalar x.2.1)
      (q0 d x) (t0 d (angle d m) x) := by
    rw [scaled,baseRaw,raw,valueCast_coord]
    simp [scaleParam,delta_zero hm,qMove,tMove,q0,t0,v0,x]
  rw [he]
  rw [Nat.zero_mul] at hq' ht ht'
  exact ⟨coord_first hq hq' _ _ _,ordinary_second rfl _ _ _ _ ht ht'⟩

def Qlabel (b : Glue.Label m d 0 y) :=
  Glue.core m b.1.val b.2.1.val * (first b.2.2.val).comp (orbitLambda m d)

def Tlabel (b : Glue.Label m d 0 y) :=
  let R := Glue.core m b.1.val b.2.1.val
  R * (centerV (n-0*m) m d R b.2.2.val).comp (orbitLambda m d)

theorem scaled_label (hm : 0 < m) (b : Glue.Label m d 0 y) (w : Normal n m b.1.val 0)
    (a : ℂ → Param n m b.1.val 0)
    (hR : monic (a (angle d m)).1 = Glue.core m b.1.val b.2.1.val)
    (hv : (a (angle d m)).2.1 = b.2.2.val) :
    first (scaled w d a (angle d m)) = Qlabel b ∧
    Nearby.secondAt (angle d m) (scaled w d a (angle d m)) = Tlabel b := by
  have hk := (Nat.le_div_iff_mul_le hm).mp (Nat.le_of_lt_succ b.1.isLt)
  obtain ⟨hq,ht⟩ := scaled_origin hm hk w a d
  have he := companion_eq hm (Nat.zero_le _) d (a (angle d m))
  unfold companion at he
  rw [hq,ht,q0,t0,he,hR,hv]
  exact ⟨rfl,rfl⟩

open Nearby.Glue in
theorem labels_injective (hm : 0 < m) (hy : UnitCount.Counts m d y)
    {b b' : Label m d 0 y} (hq : Qlabel b = Qlabel b') (ht : Tlabel b = Tlabel b') :
    b=b' := by
  obtain ⟨k,x,v⟩ := b
  obtain ⟨k',x',v'⟩ := b'
  have hk := Nat.le_of_lt_succ k.isLt
  have hk' := Nat.le_of_lt_succ k'.isLt
  have hr := (hy.admissible _ hk x).1
  have hr' := (hy.admissible _ hk' x').1
  have ha : Auxiliary.scalar v.val = Auxiliary.scalar v'.val :=
    (scalar_one _ rfl).trans (scalar_one _ rfl).symm
  dsimp only [Qlabel,Tlabel] at hq ht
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
      ((congrArg (fun u : Values k.val 0 => centerPolynomial u) hv).trans (Limit.center_eq hn _ v'))
  have hx : x=x' := ext_solution (hy.regular _ hk).1 he hf
  subst x'
  have hv' : v=v' := Subtype.ext hv
  subst v'
  rfl

theorem separate_counts (hm : 2 ≤ m) (hd : d.Coprime m) (hy : UnitCount.Counts m d y)
    {b b' : Glue.Label m d 0 y} {f f' : ℂ → Values n 0}
    (hf : Represents m d b f) (hf' : Represents m d b' f') (hne : b ≠ b') :
    ∀ᶠ z in 𝓝[≠] (angle d m), f z ≠ f' z := by
  obtain ⟨w,a,ha,hR,hv,_,rfl⟩ := hf
  obtain ⟨w',a',ha',hR',hv',_,rfl⟩ := hf'
  have hm' : 0 < m := by omega
  have hn : scaled w d a (angle d m) ≠ scaled w' d a' (angle d m) := by
    obtain ⟨hq,ht⟩ := scaled_label hm' b w a hR hv
    obtain ⟨hq',ht'⟩ := scaled_label hm' b' w' a' hR' hv'
    intro h
    rw [h] at hq ht
    exact hne (labels_injective hm' hy (hq.symm.trans hq') (ht.symm.trans ht'))
  have hc := (scaledRaw_analytic hm hd w ha).continuousAt.sub
    (scaledRaw_analytic hm hd w' ha').continuousAt
  have hu := hc.eventually_ne (sub_ne_zero.mpr hn)
  have hp := delta_punctured hm hd (UnitCount.path_pos d m) (UnitCount.path_limit d m)
  filter_upwards [hu.filter_mono nhdsWithin_le_nhds,hp] with z hz hδ
  exact fun e => hz (sub_eq_zero.mpr (unscaled_injective n (inv_ne_zero hδ) e))

end XXZ.Step61.Chart.Jac
