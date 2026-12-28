import XXZ.PhaseThreeRamifiedRows

/-! Local project port, Lean 4.19 → 4.36. Sources in ../lean/XXZ/:
FusionPhysicalRamifiedResidue. Endpoint degree uses the explicit physical companion. -/
noncomputable section
open Finset Filter Polynomial Topology

namespace XXZ.FusionPhysicalRamifiedResidue
variable {I:Type*} [Fintype I]

def steps (D c:ℤ) (j:ℕ):Finset ℤ:=(range (j+1)).image (fun i:ℕ=>c+D*(2*(i:ℤ)-j))

structure Window (f:I→ℤ) (D:ℤ) where
  c : ℤ
  j : ℕ
  s : ℤ
  positive : 0<s
  member : s∈steps D c j
  nonzero : ∀h∈steps D c j,h≠0
  smaller : ∀h∈steps D c j,h≠s→|h|<s
  lower_empty : ∀i,f i≠c-D*((j:ℤ)+1)
  upper_empty : ∀i,f i≠c+D*((j:ℤ)+1)
  occupied : ∃i,f i=s-D

/-- Choose the deepest nonintegral exponent globally. Both denominators
of the telescoped sum then lie strictly beyond all nonintegral exponents. -/
theorem exists_window (f:I→ℤ) {D:ℤ} (pD:0<D) (mirror:∀i,∃k,f k= -f i)
    (bad:∃i,¬D∣f i):Nonempty (Window f D):=by
  classical
  let T:Finset ℤ:=(univ.image f).filter (fun a=>¬D∣a)
  obtain ⟨v,vbad⟩:=bad
  have iv:f v∈T:=mem_filter.mpr ⟨mem_image.mpr ⟨v,mem_univ _,rfl⟩,vbad⟩
  let m:=T.max' ⟨_,iv⟩
  have mt:m∈T:=Finset.max'_mem _ _
  obtain ⟨ix,mbad⟩:=mem_filter.mp mt
  obtain ⟨i,_,im⟩:=mem_image.mp ix
  have max (k:I) (bad:¬D∣f k): f k ≤ m:=
    le_max' _ _ (mem_filter.mpr ⟨mem_image.mpr ⟨k,mem_univ _,rfl⟩,bad⟩)
  have lower (k:I) (bad:¬D∣f k): -m≤f k:=by
    obtain ⟨j,hj⟩:=mirror k
    have minus:¬D∣f j:=by simpa [hj] using bad
    have v:=max j minus
    omega
  have pm:0 < m:=by
    have neg:=lower i (im ▸ mbad)
    have nm:m≠0:=fun h=>mbad (h ▸ dvd_zero _)
    omega
  let s:=m+D
  let c:=s%D
  let j:ℕ:=(s/D).toNat
  have sj:0 ≤ s/D:=Int.ediv_nonneg (by dsimp [s];omega) pD.le
  have jc:(j:ℤ)=s/D:=Int.toNat_of_nonneg sj
  have decomp:c+D*(j:ℤ)=s:=by rw [jc];exact Int.emod_add_mul_ediv s D
  have nsc:¬D∣s:=by simpa [s,dvd_add_left (dvd_refl D)] using mbad
  have nz:c≠0:=fun z=>nsc (Int.dvd_iff_emod_eq_zero.mpr z)
  have pc:0<c:=lt_of_le_of_ne (Int.emod_nonneg s pD.ne') nz.symm
  have lc:c<D:=Int.emod_lt_of_pos s pD
  have noc:¬D∣c:=by
    intro dc
    obtain ⟨a,ha⟩:=dc
    apply nsc
    exact ⟨a+j,by rw [←decomp,ha];ring⟩
  have residue (a:ℤ):¬D∣c+D*a:=by simpa only [dvd_add_left (dvd_mul_right D a)] using noc
  have top:s∈steps D c j:=by
    apply mem_image.mpr
    exact ⟨j,mem_range.mpr (Nat.lt_succ_self _),by simpa only [two_mul,add_sub_cancel_right] using decomp⟩
  refine ⟨c,j,s,by dsimp [s];omega,top,?_,?_,?_,?_,?_,⟩
  · intro h hh z
    obtain ⟨k,_,eq⟩:=mem_image.mp hh
    exact residue _ ((eq.trans z).symm ▸ dvd_zero _)
  · intro h hh ne
    obtain ⟨k,hk,eq⟩:=mem_image.mp hh
    have kj:k≤j:=by simpa only [mem_range,Nat.lt_succ_iff] using hk
    have ki:(k:ℤ)≤j:=by exact_mod_cast kj
    have le:=mul_le_mul_of_nonneg_left ki pD.le
    have zero:0≤D*(k:ℤ):=mul_nonneg pD.le (Int.natCast_nonneg _)
    rw [abs_lt]
    constructor
    · nlinarith only [eq,decomp,zero,pc]
    · apply lt_of_le_of_ne _ ne
      nlinarith only [eq,decomp,le]
  · intro k atL
    have nlow:¬D∣f k:=by rw [atL,sub_eq_add_neg,←mul_neg];exact residue _
    have bound:=lower k nlow
    dsimp only [s] at decomp
    nlinarith
  · intro k atH
    have nhigh:¬D∣f k:=by rw [atH];exact residue _
    have bound:=max k nhigh
    dsimp only [s] at decomp
    nlinarith
  · exact ⟨i,by dsimp [s];omega⟩


theorem sum (L:ℕ) {u:ℂ} (nu:u≠0) (A:ℂ[X]) {D:ℤ} (pd:0<D) (c:ℤ) (j:ℕ) (y:ℂ):
    FusionWidePhysical.W L (u^D) A j (u^c*y)=
      ∑s∈steps D c j,FusionPhysicalRamifiedRows.row L u A D s y:=by
  unfold FusionWidePhysical.W steps
  rw [Finset.sum_image]
  · apply sum_congr rfl
    intro i _
    rw [FusionWidePhysical.shifted L (zpow_ne_zero D nu)]
    unfold FusionPhysicalRamifiedRows.row
    congr 1
    rw [zpow_add₀ nu,zpow_mul];ring
  · intro a _ b _ v
    have eq:=mul_left_cancel₀ pd.ne' (add_left_cancel v)
    omega

end XXZ.FusionPhysicalRamifiedResidue
