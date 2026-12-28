import StringsIX.ArcAssign
import Bridge.SixMass

/-!
The assignment with multiplicity, 13b_precision.tex:294-310, in the form of `Asg.Strings`.

R θ is the set of the roots over one component at the height θ.  If the numbers |R θ| satisfy the conclusions of Lemma B.1 for the
rows of the list, there are m_U = a_U - e_U strings of each type U in this component, and no root is used twice (`alloc_axis` for
Δ ≥ 1, `alloc_plane` for 0 < Δ < 1).  The strings of finitely many components form one family (`strings_of`).

Main results: `strings_of`, `alloc_roots`, `alloc_axis`, `alloc_plane`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open Function Set
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Asg XXZ.StringsIX.Assign

/-- **Strings from the members of finitely many components.**  In the component D ∈ 𝒟 there are m D i strings of type i ∈ T;
the r-th of them has the centre c D i r, and its k-th member is the root g D (i,r,k), which lies in the set R D θ_{i,k} of the
roots over D at the height θ_{i,k}.  If no root is used twice, these strings form a family with the given sums; strings of one
type have different centres if the numbers c D i r are different. -/
theorem strings_of {X Z ι 𝔻 : Type*} {len : ι → ℕ} {hgt : ι → ℕ → Z} {n : ℕ} (𝒟 : Finset 𝔻) (T : Finset ι)
    (hT : ∀ i ∈ T, 1 ≤ len i) {m : 𝔻 → ι → ℕ} {c : 𝔻 → ι → ℕ → X} {R : 𝔻 → Z → Set (Fin n)}
    (g : ∀ D : 𝔻, (Σ i : T, Fin (m D i) × Fin (len i)) → Fin n) (hg : ∀ D ∈ 𝒟, Injective (g D))
    (hgR : ∀ D ∈ 𝒟, ∀ w, g D w ∈ R D (hgt w.1 (w.2.2.1 + 1)))
    (hd : ∀ D ∈ 𝒟, ∀ D' ∈ 𝒟, D ≠ D' → ∀ w w', g D w ≠ g D' w') :
    ∃ S : Strings len X n,
      (∀ s, ∃ D ∈ 𝒟, S.t s ∈ T ∧ ∃ r < m D (S.t s), S.c s = c D (S.t s) r ∧
        ∀ k, S.a s k ∈ R D (hgt (S.t s) (k.1 + 1))) ∧
      (∀ i f, S.sum i f = open Classical in if i ∈ T then ∑ D ∈ 𝒟, ∑ r ∈ Finset.range (m D i), f (c D i r) else 0) ∧
      ∑ s, (len (S.t s) : ℝ) = ∑ D ∈ 𝒟, ∑ i ∈ T, (m D i : ℝ) * len i ∧
      ∀ i, (∀ D ∈ 𝒟, ∀ D' ∈ 𝒟, ∀ r < m D i, ∀ r' < m D' i, c D i r = c D' i r' → D = D' ∧ r = r') →
        ∀ s s', S.t s = i → S.t s' = i → S.c s = S.c s' → s = s' := by
  classical
  let I := Σ D : 𝒟, Σ i : T, Fin (m D i)
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  have hsum : ∀ F : 𝔻 → ι → ℕ → ℝ, ∑ s, F (e s).1 (e s).2.1 (e s).2.2 =
      ∑ D ∈ 𝒟, ∑ i ∈ T, ∑ r ∈ Finset.range (m D i), F D i r := by
    intro F
    rw [e.sum_comp fun p : I => F p.1 p.2.1 p.2.2, Fintype.sum_sigma, ← Finset.sum_coe_sort 𝒟]
    refine Finset.sum_congr rfl fun D _ => ?_
    rw [Fintype.sum_sigma, ← Finset.sum_coe_sort T]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Fin.sum_univ_eq_sum_range (fun r => F D i r) (m D i)
  let S : Strings len X n :=
    { m := Fintype.card I
      t := fun s => (e s).2.1
      c := fun s => c (e s).1 (e s).2.1 (e s).2.2
      a := fun s k => g (e s).1 ⟨(e s).2.1, (e s).2.2, k⟩
      pos := fun s => hT _ (e s).2.1.2
      inj := by
        rintro ⟨s, k⟩ ⟨s', k'⟩ h
        change g (e s).1 ⟨(e s).2.1, (e s).2.2, k⟩ = g (e s').1 ⟨(e s').2.1, (e s').2.2, k'⟩ at h
        have key : ∀ p p' : I, ∀ (k : Fin (len p.2.1)) (k' : Fin (len p'.2.1)),
            g p.1 ⟨p.2.1, p.2.2, k⟩ = g p'.1 ⟨p'.2.1, p'.2.2, k'⟩ → p = p' ∧ k.1 = k'.1 := by
          rintro ⟨⟨D, hD⟩, i, r⟩ ⟨⟨D', hD'⟩, i', r'⟩ k k' h
          have hDD : D = D' := by
            by_contra hne
            exact hd D hD D' hD' hne _ _ h
          subst hDD
          have h2 := hg D hD h
          rw [Sigma.mk.injEq] at h2
          obtain ⟨rfl, h3⟩ := h2
          have h4 := eq_of_heq h3
          rw [Prod.mk.injEq] at h4
          obtain ⟨rfl, rfl⟩ := h4
          exact ⟨rfl, rfl⟩
        obtain ⟨h1, h2⟩ := key (e s) (e s') k k' h
        obtain rfl := e.injective h1
        rw [Fin.ext h2] }
  refine ⟨S, fun s => ⟨(e s).1, (e s).1.2, (e s).2.1.2, (e s).2.2, (e s).2.2.2, rfl,
    fun k => hgR _ (e s).1.2 ⟨(e s).2.1, (e s).2.2, k⟩⟩, fun i f => ?_, ?_, fun i hi s s' h1 h2 h3 => ?_⟩
  · have h1 : S.sum i f = ∑ s, (fun D j r => if j = i then f (c D j r) else 0) (e s).1 (e s).2.1 (e s).2.2 := by
      unfold Strings.sum
      rw [Finset.sum_filter]
    rw [h1, hsum fun D j r => if j = i then f (c D j r) else 0]
    split_ifs with hi
    · refine Finset.sum_congr rfl fun D _ => ?_
      rw [Finset.sum_eq_single_of_mem i hi fun j _ hj => Finset.sum_eq_zero fun r _ => ite_eq_right hj]
      exact Finset.sum_congr rfl fun r _ => ite_eq_left rfl
    · refine Finset.sum_eq_zero fun D _ => Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun r _ => ?_
      exact ite_eq_right (show ¬ j = i from fun h => hi (h ▸ hj))
  · refine (hsum fun _ i _ => (len i : ℝ)).trans ?_
    simp
  · have key : ∀ p p' : I, (p.2.1 : ι) = i → (p'.2.1 : ι) = i →
        c p.1 p.2.1 p.2.2 = c p'.1 p'.2.1 p'.2.2 → p = p' := by
      rintro ⟨⟨D, hD⟩, ⟨j, hj⟩, r⟩ ⟨⟨D', hD'⟩, ⟨j', hj'⟩, r'⟩ a1 a2 a3
      obtain rfl : j = i := a1
      obtain rfl : j' = j := a2
      obtain ⟨b1, b2⟩ := hi D hD D' hD' r r.2 r' r'.2 a3
      subst b1
      rw [Fin.ext b2]
    exact e.injective (key _ _ h1 h2 h3)

/-- **Disjoint copies.**  R v is the set of the roots at the vertex v over one component, f the step to the next vertex and
h v the closeness to π of the edge from v to f v.  The arcs A i give disjoint strings: the r-th string of the type i takes the
copy e_i + r at each interior vertex of its arc. -/
theorem alloc_roots {V H J : Type*} [Preorder H] {n : ℕ} {f : V → V} (hf : Injective f) {h : V → H} {R : V → Finset (Fin n)}
    (A : J → Arc f (fun v => (R v).card) h) (hd : Injective fun i => ((A i).x, (A i).u))
    (hR : ∀ i i' k k', k < (A i).u → k' < (A i').u → f^[k+1] (A i).x ≠ f^[k'+1] (A i').x →
      Disjoint (R (f^[k+1] (A i).x)) (R (f^[k'+1] (A i').x))) :
    ∃ g : (Σ i, Fin (A i).m × Fin (A i).u) → Fin n, Injective g ∧
      ∀ w, g w ∈ R (f^[w.2.2.1+1] (A w.1).x) := by
  let E : (Σ v, Fin (R v).card) → Fin n := fun p => ((R p.1).equivFin.symm p.2).1
  have hE : ∀ p, E p ∈ R p.1 := fun p => ((R p.1).equivFin.symm p.2).2
  refine ⟨fun w => E (alloc A w), fun w w' hw => ?_, fun w => hE (alloc A w)⟩
  refine alloc_injective A hf hd ?_
  have h1 : (alloc A w).1 = (alloc A w').1 := by
    by_contra hne
    exact Finset.disjoint_left.1 (hR w.1 w'.1 _ _ w.2.2.2 w'.2.2.2 hne) (hE (alloc A w))
      (by rw [show E (alloc A w) = E (alloc A w') from hw]; exact hE (alloc A w'))
  have key : ∀ p p' : Σ v, Fin (R v).card, p.1 = p'.1 → E p = E p' → p = p' := by
    rintro ⟨v, a⟩ ⟨v', a'⟩ h2 h3
    obtain rfl : v = v' := h2
    have h4 : (R v).equivFin.symm a = (R v).equivFin.symm a' := Subtype.ext h3
    rw [(R v).equivFin.symm.injective h4]
  exact key _ _ h1 hw

/-- **The assignment in one component for Δ ≥ 1.**  R θ is the set of the roots over the component at the height θ.  If the
rows 1, …, N satisfy the conclusion of Lemma B.1, there are |R((j-1)t)| - |R((j+1)t)| strings of each type j ≤ N, and no root is
used twice. -/
theorem alloc_axis {t : ℝ} (ht : 0 < t) {n : ℕ} (N : ℕ) (R : ℝ → Finset (Fin n))
    (hR : ∀ a b : ℤ, a ≠ b → Disjoint (R (a*t)) (R (b*t)))
    (h1 : ∀ j ∈ Finset.Icc 1 N, ∀ k ∈ Finset.Icc 1 j, (R (((j:ℝ) - 1) * t)).card ≤ (R (axisH t j k)).card)
    (h2 : ∀ j ∈ Finset.Icc 1 N, (R (-((j:ℝ) + 1) * t)).card = (R (((j:ℝ) + 1) * t)).card) :
    ∃ g : (Σ j : Finset.Icc 1 N, Fin ((R (((j:ℕ) - 1 : ℝ) * t)).card - (R (((j:ℕ) + 1 : ℝ) * t)).card) × Fin j) → Fin n,
      Injective g ∧ ∀ w, g w ∈ R (axisH t w.1 (w.2.2.1 + 1)) := by
  have hit : ∀ (k : ℕ) (x : ℝ), (fun y : ℝ => y + 2*t)^[k] x = x + 2*k*t := fun k x => by
    induction k with
    | zero => simp
    | succ k ih => rw [iterate_succ_apply', ih]; push_cast; ring
  have hx : ∀ j k : ℕ, (fun y : ℝ => y + 2*t)^[k] (-((j:ℝ) + 1) * t) = axisH t j k := fun j k => by
    rw [hit, axisH]; ring
  have hz : ∀ j k : ℕ, axisH t j k = ((2*k - j - 1 : ℤ) : ℝ) * t := fun j k => by unfold axisH; push_cast; ring
  let A : Finset.Icc 1 N → Arc (fun y : ℝ => y + 2*t) (fun v => (R v).card) fun y => |y + t| := fun j =>
    { x := -((j:ℕ) + 1 : ℝ) * t
      u := j
      a := (R (((j:ℕ) - 1 : ℝ) * t)).card
      e := (R (((j:ℕ) + 1 : ℝ) * t)).card
      low := fun k hk hk' => by rw [hx]; exact h1 j j.2 k (Finset.mem_Icc.2 ⟨hk, hk'⟩)
      dom := fun k hk hk' => by
        have a1 : (0:ℝ) < k := by exact_mod_cast hk
        have a2 : (k:ℝ) < (j:ℕ) := by exact_mod_cast hk'
        change |_ + t| < |_ + t|
        rw [hit, show -((j:ℕ) + 1 : ℝ) * t + 2*k*t + t = (2*k - (j:ℕ)) * t by ring,
          show -((j:ℕ) + 1 : ℝ) * t + t = -((j:ℕ) * t) by ring, abs_neg, abs_mul, abs_of_pos ht,
          abs_of_nonneg (by positivity : (0:ℝ) ≤ (j:ℕ) * t)]
        exact mul_lt_mul_of_pos_right (abs_lt.2 ⟨by linarith, by linarith⟩) ht
      ends := .inl ⟨h2 j j.2, by rw [hit]; congr 2; push_cast; ring⟩ }
  obtain ⟨g, hg, hgR⟩ := alloc_roots (R := R) (fun a b h => add_right_cancel h) A
    (fun i j h => Subtype.ext (congrArg Prod.snd h)) fun i i' k k' _ _ hne => by
      have e1 : ∀ (i : Finset.Icc 1 N) k, (fun y : ℝ => y + 2*t)^[k] (A i).x = axisH t i k := fun i k => hx i k
      rw [e1, e1, hz, hz] at hne ⊢
      exact hR _ _ fun h => hne (by rw [h])
  refine ⟨g, hg, fun w => ?_⟩
  have := hgR w
  change g w ∈ R ((fun y : ℝ => y + 2*t)^[w.2.2.1+1] (-((w.1:ℕ) + 1 : ℝ) * t)) at this
  rwa [hx] at this

section Plane
open Plane
variable {α : ℝ} {K : ℕ∞}

/-- The vertex before the first member determines the type. -/
theorem start_inj (hL : IsLen α K) {i j : Species} (hi : i.mem K) (hj : j.mem K)
    (h : ((angle α i 0 : ℝ) : Circ) = ((angle α j 0 : ℝ) : Circ)) : i = j := by
  have hπ := Real.pi_pos
  have hb : ∀ {i : Species}, i.mem K → |i.sg α * i.wid α| < 1 := fun {i} hi => by
    have hd := Species.data hL i (Species.idx_mem hi)
    rw [abs_mul, i.sg_abs, one_mul, abs_of_pos hd.wid_pos]; exact hd.wid_lt
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at h
  obtain ⟨q, hq⟩ := h
  rw [zsmul_eq_mul] at hq
  have h5 : i.sg α * i.wid α - j.sg α * j.wid α = ((2 * q : ℤ) : ℝ) := by
    refine mul_left_cancel₀ hπ.ne' ?_
    unfold angle at hq
    push_cast at hq ⊢; linear_combination -hq
  have h6 := abs_lt.1 (hb hi)
  have h7 := abs_lt.1 (hb hj)
  have h8 : (2 * q : ℤ) < 2 := by exact_mod_cast (h5 ▸ (by linarith) : ((2 * q : ℤ) : ℝ) < 2)
  have h9 : (-2 : ℤ) < 2 * q := by exact_mod_cast (h5 ▸ (by linarith) : (-2:ℝ) < ((2 * q : ℤ) : ℝ))
  have h10 : 2 * q = 0 := by omega
  rw [h10, Int.cast_zero, sub_eq_zero] at h5
  exact offset_inj hL hi hj h5

/-- The vertices of a type are the iterates of the shift by 2πα. -/
theorem step_it (i : Species) (k : ℕ) :
    (fun v : Circ => v + ((2*(π*α) : ℝ) : Circ))^[k] ((angle α i 0 : ℝ) : Circ) = ((angle α i k : ℝ) : Circ) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply', ih, ← AddCircle.coe_add]; congr 1; unfold angle; push_cast; ring

/-- On the orbit of the terminal arcs no edge is closer to π than π/s, s = u + v. -/
theorem last_min {J : ℕ} (h : Complete α J) {i : Species} (hl : i.idx = J) (k : ℤ) :
    π * i.wid α ≤ dpi (angle α i 0 + k * (2*(π*α)) + π*α) := by
  have hπ := Real.pi_pos
  obtain ⟨hc, p, hp, -, -⟩ := h.rational
  have hA : (row α J).A = (row α J).c := sub_eq_zero.1 h.d_last
  have hv := v_pos α J
  set s := (row α J).u + (row α J).v with hs
  have hs0 : (0:ℝ) < (s : ℕ) := by exact_mod_cast (show 0 < s by omega)
  have hw : i.wid α = 1 / (s : ℕ) := by
    cases i with
    | U j => obtain rfl : j = J := hl; exact hA.trans hc
    | V j => obtain rfl : j = J := hl; exact hc
  obtain ⟨n, hn⟩ := dpi_attained (angle α i 0 + k * (2*(π*α)) + π*α)
  obtain ⟨ε, hε, hσ⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ i.sg α = ε := by
    rcases i.sg_cases (α := α) with h | h
    · exact ⟨1, .inl rfl, by rw [h, Int.cast_one]⟩
    · exact ⟨-1, .inr rfl, by rw [h]; norm_num⟩
  have e1 : angle α i 0 + k * (2*(π*α)) + π*α - π - 2*π*n =
      π * (1 / (s : ℕ)) * ((ε + 2 * (k * p - s * (n + 1)) : ℤ) : ℝ) := by
    unfold angle
    rw [hw, hσ, hp]
    push_cast; field_simp; ring
  have h1 : (1:ℤ) ≤ |ε + 2 * (k * p - s * (n + 1))| := Int.one_le_abs (by rcases hε with rfl | rfl <;> omega)
  have h2 : (1:ℝ) ≤ |((ε + 2 * (k * p - s * (n + 1)) : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast h1
  have h3 : 0 < π * (1 / (s : ℕ) : ℝ) := by positivity
  rw [hn, e1, abs_mul, abs_of_pos h3, hw]
  nlinarith

open Classical in
/-- **The assignment in one component for 0 < Δ < 1.**  R θ is the set of the roots over the component at the height
θ ∈ ℝ/2πℤ.  For the types i ∈ T let |R(θ_{i,u})| be the minimum of the counts at the members of a string of type i; let e_i
be the common count at the two adjacent vertices for the types of the rows before the last one, and e_i = 0 for the two
types of the last row of a finite table.  Then there are |R(θ_{i,u})| - e_i strings of each type i ∈ T, and no root is used
twice. -/
theorem alloc_plane (hL : IsLen α K) {n : ℕ} (T : Finset Species) (hT : ∀ i ∈ T, i.mem K) (R : Circ → Finset (Fin n))
    (hR : ∀ i ∈ T, ∀ i' ∈ T, ∀ k ∈ Finset.Icc 1 (i.len α), ∀ k' ∈ Finset.Icc 1 (i'.len α),
      ((angle α i k : ℝ) : Circ) ≠ ((angle α i' k' : ℝ) : Circ) →
        Disjoint (R (angle α i k : ℝ)) (R (angle α i' k' : ℝ)))
    (e : Species → ℕ)
    (h1 : ∀ i ∈ T, ∀ k ∈ Finset.Icc 1 (i.len α), (R (angle α i (i.len α) : ℝ)).card ≤ (R (angle α i k : ℝ)).card)
    (h2 : ∀ i ∈ T, (i.idx : ℕ∞) < K →
      (R (angle α i 0 : ℝ)).card = e i ∧ (R (angle α i (i.len α + 1 : ℕ) : ℝ)).card = e i)
    (h3 : ∀ i ∈ T, (i.idx : ℕ∞) = K → e i = 0) :
    ∃ g : (Σ i : T, Fin ((R (angle α i (Species.len α i) : ℝ)).card - e i) × Fin (Species.len α i)) → Fin n,
      Injective g ∧ ∀ w, g w ∈ R (angle α w.1 (w.2.2.1 + 1 : ℕ) : ℝ) := by
  have hπ := Real.pi_pos
  let f : Circ → Circ := fun v => v + ((2*(π*α) : ℝ) : Circ)
  let O : Set Circ := {v | ∃ i ∈ T, (i.idx : ℕ∞) = K ∧ ∃ k : ℤ, v = ((angle α i 0 + k * (2*(π*α)) : ℝ) : Circ)}
  let h : Circ → ℝ := fun v => -dC (v + ((π*α : ℝ) : Circ)) - if v ∈ O then 0 else π
  have hO : ∀ (i : Species) (k : ℕ), ((angle α i k : ℝ) : Circ) ∈ O ↔ ((angle α i 0 : ℝ) : Circ) ∈ O := fun i k => by
    have e1 : angle α i k = angle α i 0 + (k:ℤ) * (2*(π*α)) := by unfold angle; push_cast; ring
    constructor
    · rintro ⟨j, hj, hjK, m, hm⟩
      refine ⟨j, hj, hjK, m - k, ?_⟩
      rw [show angle α j 0 + ((m - k : ℤ) : ℝ) * (2*(π*α)) = angle α j 0 + m * (2*(π*α)) - (k:ℤ) * (2*(π*α)) by
        push_cast; ring, AddCircle.coe_sub, ← hm, ← AddCircle.coe_sub, e1, add_sub_cancel_right]
    · rintro ⟨j, hj, hjK, m, hm⟩
      refine ⟨j, hj, hjK, m + k, ?_⟩
      rw [show angle α j 0 + ((m + k : ℤ) : ℝ) * (2*(π*α)) = angle α j 0 + m * (2*(π*α)) + (k:ℤ) * (2*(π*α)) by
        push_cast; ring, AddCircle.coe_add _ _ ((k:ℤ) * (2*(π*α))), ← hm, ← AddCircle.coe_add, e1]
  have hh : ∀ (i : Species) (k : ℕ), h (angle α i k : ℝ) =
      -dpi (-(π * (1 - i.sg α * i.wid α)) + 2 * π * ((0:ℤ):ℝ) + 2 * k * (π * α)) -
        if ((angle α i 0 : ℝ) : Circ) ∈ O then 0 else π := fun i k => by
    change -dC (((angle α i k : ℝ) : Circ) + ((π*α : ℝ) : Circ)) - _ = _
    rw [← AddCircle.coe_add, dC_coe, if_congr (hO i k) rfl rfl]
    congr 3
    unfold angle; push_cast; ring
  have hdat : ∀ i : T, Species.Data α i := fun i => Species.data hL i (Species.idx_mem (hT i i.2))
  -- the value at the two ends of a terminal arc is the largest one
  have hmax : ∀ i ∈ T, (i.idx : ℕ∞) = K → ∀ y, h y ≤ -(π * i.wid α) := fun i hi hiK y => by
    have hJ : Complete α i.idx := (hiK ▸ hL : IsLen α (i.idx : ℕ∞)).complete
    change -dC (y + ((π*α : ℝ) : Circ)) - _ ≤ _
    split_ifs with hy
    · obtain ⟨j, hj, hjK, m, rfl⟩ := hy
      have e1 : j.idx = i.idx := by exact_mod_cast hjK.trans hiK.symm
      have e2 : j.wid α = i.wid α := by
        have hA : (row α i.idx).A = (row α i.idx).c := sub_eq_zero.1 hJ.d_last
        have key : ∀ l : Species, l.idx = i.idx → l.wid α = (row α i.idx).c := fun l hl => by
          cases l with
          | U l => rw [← hA, ← hl]; rfl
          | V l => rw [← hl]; rfl
        rw [key j e1, key i rfl]
      have h4 := last_min hJ e1 m
      rw [← AddCircle.coe_add, dC_coe, sub_zero, ← e2]
      linarith
    · have h4 : 0 ≤ dC (y + ((π*α : ℝ) : Circ)) := by
        induction y using QuotientAddGroup.induction_on with
        | H y =>
          obtain ⟨n, hn⟩ := dpi_attained (y + π*α)
          rw [← AddCircle.coe_add, dC_coe, hn]; exact abs_nonneg _
      have h5 : π * i.wid α < π * 1 := mul_lt_mul_of_pos_left (hdat ⟨i, hi⟩).wid_lt hπ
      linarith
  have hend : ∀ i : T, (i.1.idx : ℕ∞) = K → h (angle α i 0 : ℝ) = -(π * i.1.wid α) ∧
      h (angle α i (Species.len α i) : ℝ) = -(π * i.1.wid α) := fun i hiK => by
    have h4 : ((angle α i 0 : ℝ) : Circ) ∈ O := ⟨i, i.2, hiK, 0, by push_cast; rw [zero_mul, add_zero]⟩
    have h5 : dpi (-(π * (1 - i.1.sg α * i.1.wid α)) + 2 * π * ((0:ℤ):ℝ)) = π * i.1.wid α := by
      rw [dpi_shift, dpi_neg, dpi_tie (hdat i).wid_pos.le (hdat i).wid_lt.le i.1.sg_cases]
    constructor
    · have := hh i 0
      rw [ite_eq_left h4, sub_zero, Nat.cast_zero, mul_zero, zero_mul, add_zero, h5] at this
      exact this
    · have := hh i (Species.len α i)
      rw [ite_eq_left h4, sub_zero, ((hdat i).tiedArc 0).tied, h5] at this
      exact this
  let A : T → Arc f (fun v => (R v).card) h := fun i =>
    { x := (angle α i 0 : ℝ)
      u := Species.len α i
      a := (R (angle α i (Species.len α i) : ℝ)).card
      e := e i
      low := fun k hk hk' => by
        rw [show f^[k] ((angle α i 0 : ℝ) : Circ) = _ from step_it _ k]
        exact h1 i i.2 k (Finset.mem_Icc.2 ⟨hk, hk'⟩)
      dom := fun k hk hk' => by
        rw [show f^[k] ((angle α i 0 : ℝ) : Circ) = _ from step_it _ k, hh, hh]
        have := ((hdat i).tiedArc 0).inside k hk hk'
        rw [Nat.cast_zero, mul_zero, zero_mul, add_zero]
        linarith
      ends := by
        rcases (Species.idx_mem (hT i i.2)).2.lt_or_eq with hi | hi
        · refine .inl ⟨(h2 i i.2 hi).1, ?_⟩
          rw [show f^[Species.len α i + 1] ((angle α i 0 : ℝ) : Circ) = _ from step_it _ _]
          exact (h2 i i.2 hi).2
        · refine .inr ⟨h3 i i.2 hi, fun y => ?_, fun y => ?_⟩
          · exact (hmax i i.2 hi y).trans (hend i hi).1.ge
          · rw [show f^[Species.len α i] ((angle α i 0 : ℝ) : Circ) = _ from step_it _ _]
            exact (hmax i i.2 hi y).trans (hend i hi).2.ge }
  have hx : ∀ (i : T) k, f^[k] (A i).x = ((angle α i k : ℝ) : Circ) := fun i k => step_it _ k
  obtain ⟨g, hg, hgR⟩ := alloc_roots (R := R) (fun a b h => add_right_cancel h) A
    (fun i j h => Subtype.ext (start_inj hL (hT i i.2) (hT j j.2) (congrArg Prod.fst h))) fun i i' k k' hk hk' hne => by
      rw [hx, hx] at hne ⊢
      exact hR i i.2 i' i'.2 _ (Finset.mem_Icc.2 ⟨by omega, hk⟩) _ (Finset.mem_Icc.2 ⟨by omega, hk'⟩) hne
  refine ⟨g, hg, fun w => ?_⟩
  have := hgR w
  rwa [hx] at this

end Plane

#print axioms strings_of
#print axioms alloc_roots
#print axioms alloc_axis
#print axioms alloc_plane

end XXZ.AnnalsGibbs.TBA.Bridge.Six
