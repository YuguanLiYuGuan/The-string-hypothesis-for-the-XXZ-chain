import XXZ.PhaseThreeRadiusLayer

noncomputable section

section
/-! Angular occupation in the limit. The input compares finitely many
zeros of the two row numerators, counting multiplicity. As in
FusionPhysicalFrozenMovingCells, rows without a higher level require
no angular comparison. -/
open Filter Polynomial Finset Metric
open scoped Topology
namespace XXZ.Arithmetic.Exterior
open Step61.Fixed.Comparison Step61.Fixed.Anchor FusionPhysicalFrozenShift
open Fused.AtSign (P)
variable {n k : ℕ} {p t : ℕ → Line n}

def holes (s : Sheet p) (j : Fin (2*n)) : ℕ :=
  2 * H s.shape j + if evenRow j then 1 else 0

def closeZeros (k : ℕ) (Q R : ℂ[X]) (ε : ℝ) : Prop :=
  ∃ x y : Fin k → ℂ, factors x ∣ Q ∧ factors y ∣ R ∧
    ∀ i, 1/128 ≤ ‖x i‖ ∧ ‖x i‖ ≤ 128 ∧ ‖x i-y i‖ ≤ ε

def paired (s : Sheet p) (t : ℕ → Line n) (j : Fin (2*n)) :=
  ∀ ε : ℝ, 0 < ε → ∃ᶠ i in atTop, closeZeros (holes s j)
    (P (p i) (j.val+1)) (P (t i) (j.val+1)) ε

private theorem freeze {Q R : ℕ → ℂ[X]}
    (h : ∀ ε : ℝ, 0 < ε → ∃ᶠ i in atTop, closeZeros k (Q i) (R i) ε) :
    ∃ (φ : ℕ → ℕ) (x y : ℕ → Fin k → ℂ) (v : Fin k → ℂ),
      Tendsto φ atTop atTop ∧ Tendsto x atTop (𝓝 v) ∧ Tendsto y atTop (𝓝 v) ∧
      (∀ a, v a ≠ 0) ∧ (∀ i, factors (x i) ∣ Q (φ i)) ∧
        (∀ i, factors (y i) ∣ R (φ i)) := by
  let δ (i : ℕ) := 1/((i:ℝ)+1)
  have sel (i : ℕ) : ∃ j ≥ i, closeZeros k (Q j) (R j) (δ i) := by
    obtain ⟨j,hj,hi⟩ := ((h (δ i) (by unfold δ; positivity)).and_eventually
      (eventually_ge_atTop i)).exists
    exact ⟨j,hi,hj⟩
  choose ψ ge hv using sel
  unfold closeZeros at hv
  choose x y hx hy bd using hv
  have ht : Tendsto ψ atTop atTop := tendsto_atTop_mono ge tendsto_id
  let E : Set ℂ := {z | 1/128 ≤ ‖z‖} ∩ closedBall 0 128
  have compact : IsCompact E := (isCompact_closedBall (0:ℂ) 128).inter_left
    (isClosed_le continuous_const continuous_norm)
  have inside (i : ℕ) : x i ∈ Set.univ.pi (fun _ => E) :=
    fun a _ => ⟨(bd i a).1,mem_closedBall_zero_iff.mpr (bd i a).2.1⟩
  obtain ⟨v,hm,φ,hφ,lim⟩ := (isCompact_univ_pi fun _ => compact).tendsto_subseq inside
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨ψ ∘ φ,x ∘ φ,y ∘ φ,v,ht.comp hφ.tendsto_atTop,lim,?_,?_,fun i => hx (φ i),
    fun i => hy (φ i)⟩
  · apply tendsto_pi_nhds.mpr
    intro a
    have hd : Tendsto (fun i => x i a-y i a) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδ
        (fun _ => norm_nonneg _) (fun i => (bd i a).2.2)
    simpa only [Function.comp_apply,sub_zero,sub_sub_cancel] using
      ((tendsto_pi_nhds.mp lim) a).sub (hd.comp hφ.tendsto_atTop)
  · exact fun a => norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : 0 < (1:ℝ)/128)
      (hm a (Set.mem_univ _)).1)

theorem degree_hole (s : Sheet p) (j : Fin (2*n)) (hj : 0 < height s.f j.val) :
    (s.B j).natDegree ≤ holes s j := by
  have r := s.row j hj
  have hd := natDegree_mul (occ_monic (s.O j)).ne_zero (right_ne_zero_of_mul r.prod_ne)
  rw [← r.factor] at hd
  have hc : (occ (s.O j)).natDegree = s.shape j :=
    natDegree_multiset_prod_X_sub_C_eq_card _
  rw [hc] at hd
  have he : (G (gridSize s.shape j) (evenRow j)).natDegree ≤
      gridSize s.shape j + (if evenRow j then 1 else 0) := by
    unfold G
    apply natDegree_mul_le_of_le
    · exact (natDegree_sub_le _ _).trans (by simp)
    · split
      · exact (natDegree_add_le _ _).trans (by simp)
      · simp
  rw [hd,gridSize] at he
  unfold holes
  omega

private theorem same_hole {s : Sheet p} {u : Sheet t} {j : Fin (2*n)}
    (hs : 0 < height s.f j.val) (hu : 0 < height u.f j.val) {Q : ℂ[X]}
    (mon : Q.Monic) (a : Q ∣ s.B j) (b : Q ∣ u.B j)
    (h₁ : (s.B j).natDegree ≤ Q.natDegree) (h₂ : (u.B j).natDegree ≤ Q.natDegree) :
    s.B j = u.B j := by
  have e := eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le mon a h₁
  have f := eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le mon b h₂
  have a := (s.row j hs).neg_monic.leadingCoeff
  have b := (u.row j hu).neg_monic.leadingCoeff
  rw [leadingCoeff_neg] at a b
  have eq := neg_injective (a.trans b.symm)
  exact e.trans (by rw [eq];exact f.symm)

private theorem terminal {s : Sheet p} {j : Fin (2*n)} (h : 0 < height s.f j.val)
    (hz : H s.shape j = 0) :
    (X-C 1) ∣ s.B j ∧ (s.B j).natDegree ≤ (X-C (1:ℂ)).natDegree := by
  have r := s.row j h
  constructor
  · apply dvd_iff_isRoot.mpr
    have he := congrArg (eval (1:ℂ)) r.factor
    simp only [G,eval_mul,eval_sub,eval_pow,eval_one,eval_X,one_pow,sub_self,zero_mul] at he
    apply (mul_eq_zero.mp he.symm).resolve_left
    intro bad
    apply r.one
    rw [←occ_roots (s.O j)]
    exact (mem_roots (occ_monic _).ne_zero).mpr bad
  · rw [natDegree_X_sub_C]
    apply (degree_hole s j h).trans
    unfold holes
    rw [hz];split <;> simp

theorem occupied_of_paired (s : Sheet p) (u : Sheet t) (shape : s.shape = u.shape)
    (h : ∀ j, 0 < s.shape j → 0 < H s.shape j → paired s t j) :
    s.O = u.O := by
  funext j
  have card : (s.O j).card = (u.O j).card := congrFun shape j
  rcases Nat.eq_zero_or_pos (s.O j).card with z|hp
  · rw [Multiset.card_eq_zero.mp z,Multiset.card_eq_zero.mp (card.symm.trans z)]
  have ac := ShapeData.occupied s.data (r:=j.val) hp
  have ac' := ShapeData.occupied u.data (r:=j.val) (show 0 < (u.O j).card by rwa [←card])
  have B : s.B j = u.B j := by
    rcases Nat.eq_zero_or_pos (H s.shape j) with hz|pos
    · obtain ⟨d,hd⟩ := terminal ac hz
      obtain ⟨d',hd'⟩ := terminal ac' (j:=j) (by rwa [←shape])
      exact same_hole ac ac' (monic_X_sub_C _) d d' hd hd'
    obtain ⟨φ,x,y,v,ht,l₁,l₂,nv,d₁,d₂⟩ := freeze (Q:=fun i => P (p i) (j.val+1))
      (R:=fun i => P (t i) (j.val+1)) (h j hp pos)
    have eq : holes s j = holes u j := by rw [holes,holes,shape]
    apply same_hole ac ac' (factors_monic v)
      (divides_hole (restrictSheet s ht) j ac nv l₁ d₁)
      (divides_hole (restrictSheet u ht) j ac' nv l₂ d₂)
    · rw [factors_degree];exact degree_hole s j ac
    · rw [factors_degree,eq];exact degree_hole u j ac'
  have e := (s.row j ac).factor
  rw [shape,B,(u.row j ac').factor] at e
  have h₀ := mul_right_cancel₀ (right_ne_zero_of_mul (u.row j ac').prod_ne) e
  simpa only [occ_roots] using (congrArg Polynomial.roots h₀).symm

end XXZ.Arithmetic.Exterior
end

section
/-! The two endpoint cells in StepElevenSaturation.counts.
The proof of separation of roots of unity is the logarithm estimate
of FusionPhysicalOddAngularZeros.unique_target. A second zero at one,
including one converging to one, would contradict simplicity there. -/
open Polynomial Filter Metric
open scoped Topology
namespace XXZ.Arithmetic.Exterior
open Step61.Fixed.Comparison Step61.Fixed.Anchor FusionPhysicalFrozenShift
open Fused.AtSign (P)
variable {n d : ℕ} {p : ℕ → Line n} {B : ℂ[X]} {O : Multiset ℂ}

def gap (d : ℕ) := 1/(8*(d:ℝ))

theorem gap_lt (hd : 0 < d) : gap d < 1 := by
  have h : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  exact (div_lt_iff₀ (by linarith : 0 < 8*(d:ℝ))).mpr (by linarith)

private theorem near_one {u : ℂ} (hd : 0 < d) (eq : u^d = 1)
    (rel : ‖u-1‖ ≤ 1/(4*(d:ℝ))) : u = 1 := by
  have dp : 0 < (d:ℝ) := by exact_mod_cast hd
  have dl : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have dc : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have un : u ≠ 0 := by intro h;rw [h,zero_pow hd.ne'] at eq;exact zero_ne_one eq
  have four : 0 < 4*(d:ℝ) := by positivity
  have small : ‖u-1‖ ≤ 1/2 := rel.trans ((div_le_iff₀ four).mpr (by linarith))
  have hl := Complex.norm_log_one_add_half_le_self small
  rw [show 1+(u-1)=u by ring] at hl
  have narrow : ‖(d:ℂ)*Complex.log u‖ ≤ 1 := by
    rw [norm_mul,Complex.norm_natCast]
    rw [le_div_iff₀ four] at rel
    nlinarith only [rel,mul_le_mul_of_nonneg_left hl dp.le]
  have z := abs_le.mp ((Complex.abs_im_le_norm _).trans narrow)
  have e : Complex.exp ((d:ℂ)*Complex.log u) = 1 := by
    rw [Complex.exp_nat_mul,Complex.exp_log un,eq]
  have cut := Complex.log_exp (x:=(d:ℂ)*Complex.log u) (by linarith only [z.1,Real.pi_gt_three])
    (by linarith only [z.2,Real.pi_gt_three])
  rw [e,Complex.log_one] at cut
  have zl : Complex.log u = 0 := (mul_eq_zero.mp cut.symm).resolve_left dc
  have unit := Complex.exp_log un
  rw [zl,Complex.exp_zero] at unit
  exact unit.symm

private theorem at_endpoint (hd : 0 < d) {z : ℂ} (power : z^(2*d) = 1)
    (near : z ∈ closedBall (1:ℂ) (gap d) ∪ closedBall (-1:ℂ) (gap d)) :
    z = 1 ∨ z = -1 := by
  have g : gap d = 1/(4*((2*d:ℕ):ℝ)) := by unfold gap;push_cast;ring
  rw [g] at near
  rcases near with h|h
  · exact Or.inl (near_one (by omega) power (by simpa only [mem_closedBall,dist_eq_norm] using h))
  · have hp : (-z)^(2*d) = 1 := by simpa only [pow_mul,neg_sq] using power
    have hm : -z = 1 := near_one (by omega) hp (by
      rw [mem_closedBall,dist_eq_norm] at h
      rw [show -z-1 = -(z- -1) by ring,norm_neg]
      exact h)
    right;linear_combination -hm

def Clear (d : ℕ) (T : ℂ[X]) : Prop :=
  ∀ z : ℂ, (X-C 1)*(X-C z) ∣ T →
    z ∉ closedBall (1:ℂ) (gap d) ∪ closedBall (-1:ℂ) (gap d)

theorem clear_grid {ε : Bool} (h : Row d ε O B) (hm : -1 ∈ O) : Clear d B := by
  intro z hd hz
  have bz : B.eval z = 0 := dvd_iff_isRoot.mp (dvd_trans (dvd_mul_left _ _) hd)
  have g : (G d ε).eval z = 0 := by rw [h.factor,eval_mul,bz,mul_zero]
  have pow : z^(2*d) = 1 := by
    rw [G,eval_mul,eval_sub,eval_one,eval_pow,eval_X] at g
    rcases mul_eq_zero.mp g with k|k
    · rw [mul_comm,pow_mul,← sub_eq_zero.mp k,one_pow]
    · split at k
      · rw [eval_add,eval_one,eval_X] at k
        rw [show z = -1 by linear_combination k,pow_mul,neg_sq,one_pow,one_pow]
      · simp at k
  rcases at_endpoint h.pos pow hz with rfl|rfl
  · obtain ⟨T,eq⟩ := hd
    have e := congrArg (fun R : ℂ[X] => (derivative R).eval 1) (h.factor.trans
      (congrArg (occ O * ·) eq))
    have dn : (d:ℂ) ≠ 0 := by exact_mod_cast h.pos.ne'
    cases ε <;> simp [G,derivative_mul,derivative_X_pow,dn] at e
  · exact (h.nonzero _ hm) bz

private theorem pair_factor (z : ℂ) :
    factors ![(1:ℂ),z] = (X-C 1) * (X-C z) := by
  simp [factors,Fin.prod_univ_succ]

theorem clear_eventually (s : Sheet p) (j : Fin (2*n)) (hm : -1 ∈ s.O j) :
    ∀ᶠ i in atTop, Clear (gridSize s.shape j) (P (p i) (j.val+1)) := by
  have ac : 0 < height s.f j.val := ShapeData.occupied s.data
    (Multiset.card_pos_iff_exists_mem.mpr ⟨_,hm⟩)
  have row := s.row j ac
  let δ := gap (gridSize s.shape j)
  let U := closedBall (1:ℂ) δ ∪ closedBall (-1:ℂ) δ
  have compact : IsCompact U := (isCompact_closedBall _ _).union (isCompact_closedBall _ _)
  by_contra bad
  obtain ⟨φ,hφ,hh⟩ := exists_seq_forall_of_frequently (not_eventually.mp bad)
  have sel (i : ℕ) : ∃ z ∈ U, factors ![(1:ℂ),z] ∣ P (p (φ i)) (j.val+1) := by
    specialize hh i
    unfold Clear at hh
    push Not at hh
    obtain ⟨z,d,hz⟩ := hh
    exact ⟨z,hz,by rwa [pair_factor]⟩
  choose z hz dv using sel
  obtain ⟨w,hw,ψ,hψ,lim⟩ := compact.tendsto_subseq hz
  have nw : w ≠ 0 := by
    rintro rfl
    have lt : δ < 1 := gap_lt row.pos
    rcases hw with k|k <;> simp [mem_closedBall,lt.not_ge] at k
  have t : Tendsto (fun i => ![(1:ℂ),z (ψ i)]) atTop (𝓝 ![(1:ℂ),w]) := by
    apply tendsto_pi_nhds.mpr
    intro a
    fin_cases a
    · exact tendsto_const_nhds
    · exact lim
  have dvd : factors ![(1:ℂ),w] ∣ s.B j := divides_hole
    (restrictSheet s (hφ.comp hψ.tendsto_atTop)) j ac
    (by intro a;fin_cases a <;> simp [nw]) t (fun i => dv (ψ i))
  rw [pair_factor] at dvd
  exact clear_grid row hm w dvd hw

end XXZ.Arithmetic.Exterior
end

section
/-! Conservation of multiplicities in the moving cells. This is
PolynomialMovingGridOccupation.constant and StepElevenPair in tuple form.
A continuous ordering is never assumed. -/
open Set Polynomial Topology
namespace XXZ.Arithmetic.Exterior
variable {k : ℕ} {Q R : ℂ[X]} {ε : ℝ}

/-- At every root the angular coordinate is assigned to exactly one
of finitely many closed cells. A cell at either real endpoint lies
within ε/2 of the same reference point. -/
def Moving (k : ℕ) (Q R : ℂ[X]) (ε : ℝ) : Prop :=
  ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : CompactSpace Y)
      (_ : PreconnectedSpace Y) (K : Y → ℂ[X]) (I : Type) (_ : Finite I)
      (C : I → Y → ℂ → Prop) (u : I → ℂ) (x y : Y),
    (∀ t, (K t).Monic) ∧ (∀ t, (K t).natDegree = k) ∧
    (∀ i, Continuous fun t => (K t).coeff i) ∧
    (∀ i, IsClosed {p : {p : Y × ℂ | (K p.1).IsRoot p.2} | C i p.val.1 p.val.2}) ∧
    (∀ t z, (K t).IsRoot z → ∃! i, C i t z) ∧ K x ∣ Q ∧ K y ∣ R ∧
    (∀ z, (K x).IsRoot z → 1/128 ≤ ‖z‖ ∧ ‖z‖ ≤ 128) ∧
    (∀ i z, (K x).IsRoot z → C i x z → ‖z-u i‖ ≤ ε/2) ∧
    (∀ i z, (K y).IsRoot z → C i y z → ‖z-u i‖ ≤ ε/2)

private theorem listed {v : Fin k → ℂ} (m : Q.Monic)
    (hv : Q.roots = Finset.univ.val.map v) : Q = factors v := by
  have hp := (IsAlgClosed.splits _).eq_prod_roots_of_monic m
  rw [hv] at hp
  simpa only [factors,Multiset.map_map,Function.comp_def,Finset.prod_eq_multiset_prod] using hp

private theorem at_root {v : Fin k → ℂ} (h : Q = factors v) (i : Fin k) : Q.IsRoot (v i) := by
  rw [h,factors,IsRoot.def,eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

theorem Moving.pair (h : Moving k Q R ε) : closeZeros k Q R ε := by
  classical
  obtain ⟨Y,_,_,_,_,K,I,_,C,u,x,y,mon,deg,cc,closed,unique,dv,dw,shell,cx,cy⟩ := h
  let G := {p : Y × ℂ | (K p.1).IsRoot p.2}
  let cell (i : I) := {p : G | C i p.val.1 p.val.2}
  have clopen (i : I) : IsClopen (cell i) := by
    have comp : (cell i)ᶜ = ⋃ l : {l : I // l ≠ i}, cell l.val := by
      ext p
      obtain ⟨s,hs,only⟩ := unique p.val.1 p.val.2 p.property
      simp only [mem_compl_iff,cell,mem_ofPred_eq,mem_iUnion]
      constructor
      · intro no
        exact ⟨⟨s,fun e => no (e ▸ hs)⟩,hs⟩
      · rintro ⟨⟨l,ne⟩,hl⟩ hi
        exact ne ((only _ hl).trans (only _ hi).symm)
    refine ⟨closed i,isClosed_compl_iff.mp ?_⟩
    rw [comp]
    exact isClosed_iUnion_of_finite fun j => closed j.val
  obtain ⟨v,hv⟩ := enumerate_roots (deg x)
  have eq := listed (mon x) hv.symm
  choose label good using fun i => (unique x (v i) (at_root eq i)).exists
  let S : Set Y := {t | ∃ w : Fin k → ℂ, (K t).roots = Finset.univ.val.map w ∧
    ∀ i, C (label i) t (w i)}
  have all : IsClopen S := by
    apply (continuous_boolIndicator_iff_isClopen S).mp
    apply descend K mon deg cc
    let T := {p : Y × (Fin k → ℂ) | K p.1 = ∏ j, (X-Polynomial.C (p.2 j))}
    let pick (j : Fin k) (p : T) : G := ⟨(p.val.1,p.val.2 j),at_root (v:=p.val.2)
      (Q:=K p.val.1) p.property j⟩
    have pc (j : Fin k) : Continuous (pick j) := by
      apply Continuous.subtype_mk
      exact (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_apply j).comp (continuous_snd.comp continuous_subtype_val))
    have roots (p : T) : (K p.val.1).roots = Finset.univ.val.map p.val.2 := by
      rw [p.property,roots_tuple]
    change ContinuousOn (Prod.fst ⁻¹' S).boolIndicator T
    rw [continuousOn_boolIndicator_iff_isClopen]
    change IsClopen {p : T | p.val.1 ∈ S}
    have e : {p : T | p.val.1 ∈ S} = ⋃ a : Equiv.Perm (Fin k), ⋂ j,
        pick (a j) ⁻¹' cell (label j) := by
      ext p
      simp only [S,mem_ofPred_eq,mem_iUnion,mem_iInter,mem_preimage]
      constructor
      · rintro ⟨w,hw,ok⟩
        obtain ⟨a,ha⟩ := reindex_roots (hw.symm.trans (roots p))
        refine ⟨a,fun j => ?_⟩
        change C _ _ (p.val.2 (a j))
        rw [ha]
        exact ok j
      · rintro ⟨a,ha⟩
        exact ⟨fun j => p.val.2 (a j),(roots p).trans (tuple_perm _ a).symm,ha⟩
    rw [e]
    exact isClopen_iUnion_of_finite fun a => isClopen_iInter_of_finite fun j =>
      (clopen _).preimage (pc _)
  have mem : y ∈ S := (all.eq_univ ⟨x,v,hv.symm,good⟩).ge (mem_univ _)
  obtain ⟨w,hw,ok⟩ := mem
  have eq' := listed (mon y) hw
  rw [eq] at dv
  rw [eq'] at dw
  refine ⟨v,w,dv,dw,fun i => ⟨(shell _ (at_root eq i)).1,(shell _ (at_root eq i)).2,?_⟩⟩
  have a := cx _ _ (at_root eq i) (good i)
  have b := cy _ _ (at_root eq' i) (ok i)
  rw [norm_sub_rev] at b
  exact (norm_sub_le_norm_sub_add_norm_sub _ (u (label i)) _).trans (by linarith)

end XXZ.Arithmetic.Exterior
end

