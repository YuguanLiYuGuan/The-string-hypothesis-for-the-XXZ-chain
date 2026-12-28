import XXZ.PhaseThreeJacRatio
import XXZ.PhaseThreeJacRepresent
import XXZ.PhaseThreeUnitCount

/-! Current coordinates of one branch on a punctured neighbourhood of
a root of unity. The determinant in the conclusion is the derivative
of the actual unscaled map, not the derivative of the limiting system. -/
noncomputable section
open Polynomial Complex Module Filter
open scoped Topology
namespace XXZ.Step61.Chart.Jac
open Step37 FcWronskian Step60.Fusion Orbit Auxiliary Nearby
variable {n m d k : ℕ} {y : Limit.Point n}

theorem original_of_output (hm : 0 < m) {η : ℂ} (hs : sinh η ≠ 0)
    (hp : δ m η ≠ 0) (hk : k*m ≤ n) (w : Normal n m k 0) (d : ℕ)
    (a : ℂ → Param n m k 0)
    (he : output w d (η,a η) = target y) :
    original n η (recovered w d a η) = Limit.segment n n 0 y := by
  rw [output_regular hm hs hp hk] at he
  let u := original n η (recovered w d a η)
  have ht : target (baseCoeffs u) = target y := (basePoly_eval u).symm.trans he
  rw [← target_inj n ht]
  funext i
  exact (base_segment u i).symm

theorem regular_chart (hm : 2 ≤ m) (hd : d.Coprime m) (hk : k*m ≤ n)
    (hy : UnitCount.Counts m d y)
    {w : Normal n m k 0} {x p : Param n m k 0}
    (hc : IsCoprime (first x.2.1) (second ordinary x.2.1))
    (ht : TransverseAt d (monic x.1) (first x.2.1) (companion d x) w)
    (hp : scaleParam 0 p = x) (ho : output w d (angle d m,p) = target y) :
    ∃ a : ℂ → Param n m k 0, AnalyticAt ℂ a (angle d m) ∧ a (angle d m) = p ∧
      (∀ᶠ z in 𝓝 (angle d m), output w d (z,a z) = target y) ∧
      MeromorphicAt (fun z => origJ n z (recovered w d a z)) (angle d m) ∧
      meromorphicOrderAt (fun z => origJ n z (recovered w d a z)) (angle d m) =
        ((-((m:ℤ)-2)*k : ℤ) : WithTop ℤ) := by
  have hm' : 0 < m := by omega
  have hx := baseRaw_at w hm' d x
  have hj : Function.Injective (partialMap (baseRaw w d) (angle d m,x)) := by
    apply partial_inj hx
    exact fun v h => raw_regular hm' hk (Nat.zero_le k) x ht
      (companion_coprime hm' (Nat.zero_le k) d x hc) v (baseRaw_flat h)
  have hreg := hy.regular k ((Nat.le_div_iff_mul_le hm').mpr hk)
  have hf := output_at w hm hd p
  have hi : Function.Injective (partialMap (output w d) (angle d m,p)) := by
    apply partial_inj hf
    subst x
    exact regular_solution hm hd hk (Nat.zero_le k) hreg p ht ho
  obtain ⟨a,ha,he,h⟩ := branch hf
    (by rw [param_dim hm' hk (Nat.zero_le k)];simp [Limit.Point,Limit.Id]) hi
  refine ⟨a,ha,he,h.mono (fun _ h => h.trans ho),?_⟩
  exact order_of_branch hm hd hk a ha (by rw [he,hp]) (by rw [he];exact hi) hj

set_option maxHeartbeats 490000 in
theorem solution (hm : 2 ≤ m) (hd : d.Coprime m) (hy : UnitCount.Counts m d y)
    (b : Glue.Label m d 0 y) :
    ∃ f : ℂ → Values n 0, Represents m d b f ∧
      (∀ᶠ z in 𝓝[≠] angle d m, original n z (f z) = Limit.segment n n 0 y) ∧
      MeromorphicAt (fun z => origJ n z (f z)) (angle d m) ∧
      meromorphicOrderAt (fun z => origJ n z (f z)) (angle d m) =
        ((-((m:ℤ)-2)*b.1.val : ℤ) : WithTop ℤ) := by
  obtain ⟨⟨k,hl⟩,a,v⟩ := b
  have hk' := Nat.le_of_lt_succ hl
  have hm' : 0 < m := by omega
  have hk := (Nat.le_div_iff_mul_le hm').mp hk'
  have hkn := (Nat.le_mul_of_pos_right k hm').trans hk
  have had := hy.admissible k hk' a
  have hc := Limit.local_coprime (r:=0) hkn a.val had v
  obtain ⟨hR,hD⟩ := Glue.core_deg m k a.val
  let x := origin n m (Glue.core m k a.val) v.val
  have hR' : monic x.1 = Glue.core m k a.val := monic_take hR hD
  obtain ⟨p,w,ht,hp,ho,h₁,h₂⟩ := Glue.lift_chart (y:=y) hm hd hk (Nat.zero_le k)
    x a.val rfl hc a.property hR' had.1 (Limit.center_eq (r:=0) hkn a.val v)
  obtain ⟨u,hu,he,heq,hJ,hord⟩ := regular_chart (w:=w) (x:=x) (p:=p) hm hd hk hy hc ht hp ho
  have hp₁ : monic (u (angle d m)).1 = Glue.core m k a.val := by rw [he];exact h₁
  have hp₂ : (u (angle d m)).2.1 = v.val := by rw [he];exact h₂
  refine ⟨recovered w d u,⟨w,u,hu,hp₁,hp₂,heq,rfl⟩,?_,hJ,hord⟩
  filter_upwards [heq.filter_mono nhdsWithin_le_nhds,delta_event hm hd] with z hz ht'
  exact original_of_output hm' ht'.1 ht'.2 hk w d u hz

end XXZ.Step61.Chart.Jac

