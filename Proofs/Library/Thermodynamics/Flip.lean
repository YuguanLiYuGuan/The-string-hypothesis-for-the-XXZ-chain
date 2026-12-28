import XXZ.PhaseFourEven
/-! Reversing an angle reverses the grid of exceptional nodes. -/
noncomputable section
open Polynomial Finset Filter Real
open scoped Topology
namespace XXZ.Step70.Reflect
open Step65 Arithmetic
variable {n : ℕ} {a x : ℝ}
open Shift Near Step65.Angle

theorem node_neg {s k : ℕ} (hk : k < s) :
    Near.node s (s-k) = -Near.node s k := by
  have hs : (s:ℝ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by omega)
  rw [Near.node,Near.node,Nat.cast_sub hk.le,
    show ((s:ℝ)-k)*π/s = π - k*π/s by field_simp,cos_pi_sub,mul_neg]

theorem grid_neg {y : ℝ} (hy : y ∈ grid n) : -y ∈ grid n := by
  obtain ⟨s,hs,hy⟩ := mem_biUnion.mp hy
  obtain ⟨k,hk,hl,hp,rfl⟩ := nodes_mem hy
  exact mem_biUnion.mpr ⟨s,hs,mem_image.mpr ⟨s-k,mem_filter.mpr
    ⟨mem_Ico.mpr ⟨by omega,by omega⟩,((Nat.coprime_self_sub_right hl.le).mpr hp.symm).symm⟩,
      node_neg hl⟩⟩

theorem avoids {ε : ℝ} (he : Avoids n ε (2*point a)) : Avoids n ε (2*point (1-a)) := by
  rw [point_neg,mul_neg]
  refine ⟨by linarith [he.2.1],by linarith [he.1],fun z hz => ?_⟩
  rw [show -(2*point a)-z = -(2*point a - -z) by ring,abs_neg]
  exact he.2.2 _ (grid_neg hz)

theorem loss (n : ℕ) (x : ℝ) : Poles.loss n (-x) = Poles.loss n x := by
  rw [Poles.loss,Poles.loss,Poles.idx,sum_sigma,sum_sigma]
  congr 1
  refine sum_congr rfl fun s hs => ?_
  have hb (k : ℕ) (hk : k ∈ numerators s) : s-k ∈ numerators s := by
    obtain ⟨h1,h2,h3⟩ := valid (mem_Icc.mp hs).1 hk
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),(Nat.coprime_self_sub_right h2.le).mpr h3⟩
  refine sum_nbij' (s-·) (s-·) hb hb (fun i hi => Nat.sub_sub_self (mem_range.mp
    (mem_filter.mp hi).1).le) (fun i hi => Nat.sub_sub_self (mem_range.mp (mem_filter.mp hi).1).le) ?_
  intro k hk
  have h : Angle.node s (s-k) = -Angle.node s k := node_neg (mem_range.mp (mem_filter.mp hk).1)
  simp only [Poles.term,Poles.pt,h,show -x-Angle.node s k = -(x - -Angle.node s k) by ring,abs_neg]

theorem Jnorm (hc : Ray.calibrated n) (ha : a ∈ Set.Ioo (0:ℝ) 1) (hi : Irrational a) :
    Ray.Jnorm n (1-a) = Ray.Jnorm n a := by
  obtain ⟨b,hb⟩ := hc
  have h := hb (1-a) ⟨by linarith [ha.2],by linarith [ha.1]⟩ (by simpa using hi.natCast_sub 1)
  rw [trace,←hb a ha hi,Ray.normalized,Ray.normalized,Ray.endpointTerm,Ray.endpointTerm,point_neg,mul_neg,loss,neg_sq] at h
  linarith

end XXZ.Step70.Reflect
end
