import XXZ.PhaseThreeRamifiedEndpoints
import XXZ.PhaseThreeRamifiedResidue

/-! Local project port, Lean 4.19 → 4.36. Sources in ../lean/XXZ/:
FusionPhysicalRamifiedIntegrality. Endpoint degree uses the explicit physical companion. -/
noncomputable section
open Polynomial Filter Complex Finset Topology
namespace XXZ.FusionPhysicalRamifiedIntegrality
open FusionPhysicalRamifiedRows (weight)
open FusionPhysicalRamifiedResidue (steps)
open FusionPhysicalFrozenRows (Germ)
open FusionPhysicalMarkedContinuation (Equations)

open FusionPhysicalFrozenRows (positive_pow)
variable {I S:Type*} [Fintype I] {l:Filter S} [NeBot l] {u:S→ℂ} {A Q:S→ℂ[X]} {f:I→ℤ} {b:I→ℂ}

theorem of_equations {L:ℕ} {D:ℤ} (g:Germ l u A f b) (nu:∀ᶠ t in l,u t≠0)
    (lim:Tendsto u l (𝓝 0)) (nz:∀i,b i≠0) (eqs:∀ᶠ t in l,Equations L ((u t)^D) (A t) (Q t))
    (pd:0<D) (i:I):D∣f i:=by
  classical
  by_contra no
  have hrec:=eqs.mono fun _ e=>e.reciprocal
  have mirror (k:I):∃k',f k'= -f k:=by
    obtain ⟨k',e,_⟩:=FusionPhysicalRamifiedRows.opposite g nu lim L hrec nz k
    exact ⟨k',e⟩
  obtain ⟨w⟩:=FusionPhysicalRamifiedResidue.exists_window f pd mirror ⟨i,no⟩
  apply FusionPhysicalRamifiedEndpoints.no_pole (c:=w.c) (j:=w.j) (s:=w.s) (k:=weight f D w.s) g nu lim nz eqs pd
    (fun k hk=>w.nonzero _ (mem_image.mpr ⟨k,hk,rfl⟩)) w.lower_empty w.upper_empty w.occupied
  intro y good
  have act:=w.occupied
  obtain ⟨k,hk⟩:=act
  have dom:=FusionPhysicalRamifiedRows.dominant g nu lim L D hrec nz (steps D w.c w.j) w.positive w.member
    (fun h hm hs=>⟨w.nonzero h hm,w.smaller h hm hs⟩) ⟨k,hk.ge⟩ good
  apply dom.congr'
  filter_upwards [nu] with t nt
  rw [FusionPhysicalRamifiedResidue.sum L nt (A t) pd w.c w.j y]

end XXZ.FusionPhysicalRamifiedIntegrality
