import XXZ.PhaseThreeRamifiedCommon
import XXZ.PhaseThreePrimitiveTelescope

/-! Local project port, Lean 4.19 → 4.36. Sources in ../lean/XXZ/:
FusionPhysicalAnnulus through telescope, FrozenFusionDegree (shift,bare), restricted Equations. Endpoint degree uses the explicit physical companion. -/
noncomputable section
open Polynomial Finset
namespace XXZ.FusionPhysicalAnnulus
open FusionWidePhysical (V W)

open WronskianFusionEndpoint (ClearedWronskian)

def idx (j i : ℕ) : ℤ := 2*(i:ℤ)-j
def edge (j : ℕ) : ℤ := (j:ℤ)+1
def shiftP (q : ℂ) (e : ℤ) (A : ℂ[X]) := A.comp (C (q^e)*X)
def rat (q : ℂ) (e : ℤ) (A P : ℂ[X]) (Y : ℂ) := P.eval (q^e*Y)/A.eval (q^e*Y)
def bare (q : ℂ) (e : ℤ) (Y : ℂ) := 2*(q^e*Y-1)/(q^e*Y+1)

def Ordinary (q : ℂ) (A : ℂ[X]) (j : ℕ) (Y : ℂ) : Prop :=
  (∀ i∈range (j+1), q^(idx j i)*Y+1≠0) ∧
    ∀ i∈range (j+2), A.eval (q^(idx j i-1)*Y)≠0

private theorem row {q Y:ℂ} {A P:ℂ[X]} {L:ℕ} (nq:q≠0) (w:ClearedWronskian L q A P)
    (j i:ℕ) (ho:Ordinary q A j Y) (hi:i∈range (j+1)) :
    V L q A (idx j i) Y=rat q (idx j i-1) A P Y-rat q (idx j (i+1)-1) A P Y+bare q (idx j i) Y := by
  let e := idx j i
  have n : idx j (i+1)-1=e+1 := by unfold e idx;push_cast;ring
  have m : q⁻¹*(q^e*Y)=q^(e-1)*Y := by rw [zpow_sub₀ nq,zpow_one];ring
  have p : q*(q^e*Y)=q^(e+1)*Y := by rw [zpow_add₀ nq,zpow_one];ring
  have h := w (q^e*Y)
  rw [m,p] at h
  have hL := ho.2 i (mem_range.mpr (by have := mem_range.mp hi;omega))
  have hR := ho.2 (i+1) (mem_range.mpr (by have := mem_range.mp hi;omega))
  rw [n] at hR
  change _ = rat q (e-1) A P Y-rat q (idx j (i+1)-1) A P Y+bare q e Y
  unfold V rat bare
  change 2*(q^e*Y-1)^(2*L+1)/_=_
  rw [h,n]
  dsimp only [e] at *
  rw [div_eq_iff (mul_ne_zero (mul_ne_zero (ho.1 i hi) hL) hR)]
  generalize (q^(idx j i-1)*Y) = x at *
  generalize (q^(idx j i+1)*Y) = z at *
  field_simp [ho.1 i hi,hL,hR] <;> ring

theorem telescope {q:ℂ} {A P:ℂ[X]} {L:ℕ} (nq:q≠0) (w:ClearedWronskian L q A P)
    (j:ℕ) (Y:ℂ) (ho:Ordinary q A j Y) :
    W L q A j Y=rat q (-(edge j)) A P Y-rat q (edge j) A P Y+
      ∑ i∈range (j+1),bare q (idx j i) Y := by
  have r := sum_congr (rfl : range (j+1)=range (j+1)) (fun i hi => row nq w j i ho hi)
  change (∑i∈range (j+1),V L q A (idx j i) Y)=_
  rw [r,sum_add_distrib]
  have t (f:ℕ→ℂ) (n:ℕ) : ∑ i∈range n,(f i-f (i+1))=f 0-f n := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,ih];abel
  rw [t (fun i => rat q (idx j i-1) A P Y)]
  rw [show idx j 0-1= -(edge j) by unfold idx edge;push_cast;ring,
    show idx j (j+1)-1=edge j by unfold idx edge;push_cast;ring]

end XXZ.FusionPhysicalAnnulus

namespace XXZ.FusionPhysicalMarkedContinuation
open WronskianFusionEndpoint

structure Equations (L : ℕ) (q : ℂ) (A P : ℂ[X]) : Prop where
  degree : A.natDegree ≤ L
  reciprocal : ∀ z : ℂ, z ≠ 0 → A.eval z = z^L * A.eval z⁻¹
  wronskian : ClearedWronskian L q A P
  bound : P.natDegree ≤ L

end XXZ.FusionPhysicalMarkedContinuation
namespace XXZ.FusionPhysicalFrozenFusionDegree
open FusionPhysicalAnnulus (shiftP)
open FusionPhysicalFrozenRows (positive_pow)
open Filter Topology
variable {S : Type*} {l : Filter S} {q : S → ℂ}

theorem shift (q:ℂ) (e:ℤ) (A:ℂ[X]):(shiftP q e A).natDegree≤A.natDegree:=by
  apply natDegree_comp_le.trans
  simpa using Nat.mul_le_mul_left A.natDegree ((natDegree_C_mul_le (q^e) (X:ℂ[X])).trans_eq natDegree_X)

theorem bare {w:ℂ} (nw:w≠0) (minus:w≠ -1) (nq:∀ᶠ t in l,q t≠0)
    (lim:Tendsto q l (𝓝 0)) (e:ℤ):∀ᶠ t in l,(q t)^e*w+1≠0:=by
  rcases lt_trichotomy e 0 with lo|rfl|hi
  · have small:=positive_pow (l:=l) lim (show 0< -e by omega)
    have safe:∀ᶠ t in l,w+(q t)^(-e)≠0:=by simpa using ((tendsto_const_nhds (x:=w)).add small).eventually_ne (by simpa only [add_zero] using nw : w+0≠0)
    filter_upwards [nq,safe] with t nz ok bad
    apply ok
    rw [zpow_neg]
    field_simp [zpow_ne_zero e nz]
    linear_combination bad
  · exact Eventually.of_forall (fun _=>by simpa [add_eq_zero_iff_eq_neg] using minus)
  · have small:=positive_pow (l:=l) lim hi
    simpa using ((small.mul_const w).add_const 1).eventually_ne (by simp : (0:ℂ)*w+1≠0)

end XXZ.FusionPhysicalFrozenFusionDegree
