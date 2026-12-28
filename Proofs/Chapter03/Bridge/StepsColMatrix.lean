import Bridge.ExtraAxisFusion

/-!
05_column.tex:160-169: the quotient (3.22) is entire already for the matrix.

A site of spin m/2 is a group of m elementary sites, and the column with the auxiliary spin l/2 acts on the functions that are
symmetric in each group.  For one group let 𝓛_l be the product of its gates before the trace.  Fusion of the auxiliary spins l/2
and 1/2 before the trace (`ordered_fuse`) and fusion of the group for the auxiliary spin 1/2 (`restrict_site`) give for l < m by
induction

    Q*_m(r+(l-1)η) 𝓛_{l+1} = Q*_{m-1}(r+lη) Q*_{m-l}(r-η) · (entire),   r = ξ - y,

and Q*_{m-1}(r+lη) Q*_{m-l}(r-η) = Q*_m(r+(l-1)η) Q*_{m-l-1}(r).  The common factor is cancelled where it is not zero, and then
everywhere by continuity in y (`group_reduced`).  For l ≥ m there is no factor to remove, and the same step shows that 𝓛_{l+1}
preserves the functions that are symmetric in the group.  The column is the trace of the product over the groups.  So its matrix
is ∏_j Q*_{m_j-l}(r_j) times an entire matrix, for all groups, arguments and weights (`matrix_reduced`).

`pairs_reduced` is this for the column (3.18) with pairs of any dimensions ≥ 2, any centres and displacements, and
`entry_reduced` is (3.22) for the functions 𝒯_D of any vector.  They need no simple eigenvalue, no small displacement and no
condition on the centres.
-/

set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open Filter
open scoped Topology

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open StringsIX StringsIX.QtmClose
open Distinct (phi)
open Distinct.ColumnTrace
open XXZ.Bethe
open Step61.Site.Fusion (Aux)
open Step61.Site.Fusion.Spin (slot inc Space)
open StringsIX.QtmClose.Expansion
open AxisPair ExtraAxis
open Column (Qs Qs_add Qs_zero)
open Function (update update_of_ne update_comm)

local notation "mult" => StringsIX.QtmClose.Expansion.multiplicity

/-! ### Products of gates before the trace -/

section Gates
variable {f : ℂ → ℂ} {I : Type} [DecidableEq I] {M : ℕ} {η : ℂ}

theorem local_congr {g h : Aux I} (H : ∀ k ≤ M, ∀ x, g k x = h k x) (v : ℂ) (i : I) {k : ℕ} (hk : k ≤ M) (x : I → Bool) :
    localAction f M η v i g k x = localAction f M η v i h k x := by
  unfold localAction
  rw [H k hk]
  split_ifs with h1 h2 h2
  · rw [H (k+1) h2]
  · rfl
  · rw [H (k-1) (by omega)]
  · rfl

theorem ordered_cons (v : I → ℂ) (i : I) (l : List I) (e : Aux I) :
    ordered f M η v (i :: l) e = localAction f M η (v i) i (ordered f M η v l e) := rfl

theorem ordered_congr {g h : Aux I} (H : ∀ k ≤ M, ∀ x, g k x = h k x) (v : I → ℂ) (l : List I) :
    ∀ k ≤ M, ∀ x, ordered f M η v l g k x = ordered f M η v l h k x := by
  induction l with
  | nil => exact H
  | cons i l ih => exact fun k hk x => local_congr ih (v i) i hk x

theorem ordered_sum {S : Type} (s : Finset S) (c : S → ℂ) (e : S → Aux I) (v : I → ℂ) (l : List I) : ∀ k x,
    ordered f M η v l (fun k x => ∑ t ∈ s, c t * e t k x) k x = ∑ t ∈ s, c t * ordered f M η v l (e t) k x := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons i l ih =>
    intro k x
    simp only [ordered_cons]
    simp only [localAction, ih]
    split_ifs <;> simp only [Finset.mul_sum, ← Finset.sum_add_distrib, add_zero] <;>
      exact Finset.sum_congr rfl fun _ _ => by ring

theorem ordered_smul (c : ℂ) (g : Aux I) (v : I → ℂ) (l : List I) (k : ℕ) (x : I → Bool) :
    ordered f M η v l (fun k x => c * g k x) k x = c * ordered f M η v l g k x := by
  simpa using ordered_sum (f := f) (M := M) (η := η) {()} (fun _ => c) (fun _ => g) v l k x

theorem local_comm {i j : I} (hij : i ≠ j) (a b : ℂ) (N : ℕ) (G : ℕ → ℕ → (I → Bool) → ℂ) (k r : ℕ) (x : I → Bool) :
    localAction f M η a i (fun k => localAction f N η b j (G k) r) k x =
      localAction f N η b j (fun r => localAction f M η a i (fun k => G k r) k) r x := by
  simp only [localAction, update_of_ne hij, update_of_ne hij.symm, update_comm hij]
  split_ifs <;> ring

/-- Gates of two auxiliary spins at different sites commute. -/
theorem ordered_comm {i : I} {l : List I} (hi : i ∉ l) (v : I → ℂ) (b : ℂ) (N : ℕ) (G : ℕ → ℕ → (I → Bool) → ℂ) :
    ∀ (k r : ℕ) (x : I → Bool), ordered f M η v l (fun k => localAction f N η b i (G k) r) k x =
      localAction f N η b i (fun r => ordered f M η v l (fun k => G k r) k) r x := by
  induction l with
  | nil => exact fun _ _ _ => rfl
  | cons j l ih =>
    intro k r x
    have h := ih fun h => hi (List.mem_cons_of_mem j h)
    have hj : j ≠ i := fun h => hi (h ▸ List.mem_cons_self)
    rw [ordered_cons, show ordered f M η v l (fun k => localAction f N η b i (G k) r) =
      fun k => localAction f N η b i (fun r => ordered f M η v l (fun k => G k r) k) r from
        funext fun k => funext fun x => h k r x]
    exact local_comm hj (v j) b N (fun k r => ordered f M η v l (fun k => G k r) k) k r x

/-- Fusion of the auxiliary spins M/2 and 1/2 before the trace: on the symmetric subspace their product over the sites is the
product for (M+1)/2 times a scalar. -/
theorem ordered_fuse (h0 : f 0 = 0) (hd : ∀ v a b, f (v+a) * f (v+b) - f a * f b = f (v+(a+b)) * f v) {l : List I} (hl : l.Nodup)
    (v : I → ℂ) (e : Aux I) : ∀ (b : Bool), ∀ k ≤ M, ∀ x,
    ordered f M η v l (fun k => ordered f 1 η (fun i => v i + M*η) l (fun r => e (k+r)) b.toNat) k x =
      (l.map fun i => f (v i + M*η)).prod * ordered f (M+1) η v l e (k + b.toNat) x := by
  induction l with
  | nil => intro b k _ x; simp [ordered]
  | cons i l ih =>
    intro b k hk x
    obtain ⟨hi, hl⟩ := List.nodup_cons.1 hl
    have ih := ih hl
    set P := (l.map fun i => f (v i + M*η)).prod with hP
    set E := ordered f (M+1) η v l e with hE
    have h1 : ∀ k ≤ M, ∀ x, ordered f M η v l
        (fun k => ordered f 1 η (fun i => v i + M*η) (i :: l) (fun r => e (k+r)) b.toNat) k x =
          P * freshF f η (v i + M*η) i (inc E) b k x := by
      intro k hk x
      refine (ordered_comm hi v (v i + M*η) 1 (fun k r => ordered f 1 η (fun i => v i + M*η) l (fun r => e (k+r)) r)
        k b.toNat x).trans ?_
      rw [ExtraAxis.fresh_site, freshF, ih b k hk x, ih (x i) k hk (update x i b)]
      by_cases h : x i = b
      · rw [ite_eq_left h.symm, ite_eq_left h]; unfold inc; ring
      · rw [ite_eq_right (Ne.symm h), ite_eq_right h]; unfold inc; ring
    rw [ordered_cons]
    refine (local_congr h1 (v i) i hk x).trans ?_
    have h2 := ordered_smul (f := f) (M := M) (η := η) P (freshF f η (v i + M*η) i (inc E) b) v [i] k x
    refine h2.trans ?_
    change P * localAction f M η (v i) i (freshF f η (v i + M*η) i (inc E) b) k x = _
    rw [symmetric h0 hd η (v i) i E b hk x, List.map_cons, List.prod_cons, ordered_cons, ← hP, ← hE]
    unfold inc; ring

theorem ordered_zero (v : I → ℂ) (l : List I) (e : Aux I) (x : I → Bool) :
    ordered f 0 η v l e 0 x = (l.map fun i => f (v i)).prod * e 0 x := by
  induction l with
  | nil => simp [ordered]
  | cons i l ih =>
    rw [ordered_cons]
    simp [localAction, ih, mul_assoc]

theorem ordered_diff (hf : Differentiable ℂ f) {v : ℂ → I → ℂ} (hv : ∀ i, Differentiable ℂ fun y => v y i) {e : ℂ → Aux I}
    (he : ∀ k x, Differentiable ℂ fun y => e y k x) (l : List I) :
    ∀ k x, Differentiable ℂ fun y => ordered f M η (v y) l (e y) k x := by
  induction l with
  | nil => exact he
  | cons i l ih =>
    intro k x
    change Differentiable ℂ fun y => localAction f M η (v y i) i (ordered f M η (v y) l (e y)) k x
    have h1 : ∀ c : ℂ, Differentiable ℂ fun y => f (v y i + c) := fun c => hf.comp ((hv i).add_const c)
    unfold localAction
    split_ifs
    · exact ((h1 _).mul (ih _ _)).add ((ih _ _).const_mul _)
    · exact ((h1 _).mul (ih _ _)).add (differentiable_const _)
    · exact ((h1 _).mul (ih _ _)).add ((ih _ _).const_mul _)
    · exact ((h1 _).mul (ih _ _)).add (differentiable_const _)

theorem gate_diff {J : Type} (m : J → ℕ) [DecidableEq J] (hf : Differentiable ℂ f) (h0 : f 0 = 0) {u : ℂ → ℂ}
    (hu : Differentiable ℂ u) {g : ℂ → Expansion.Joint m} (hg : ∀ b X, Differentiable ℂ fun y => g y b X) (j : J) (b : Bool)
    (X : Config m) : Differentiable ℂ fun y => gateF f m η (u y) j (g y) b X := by
  have h1 : ∀ c : ℂ, Differentiable ℂ fun y => f (u y + c) := fun c => hf.comp (hu.add_const c)
  simp only [gateF_act m h0, actF]
  cases b
  · exact ((h1 _).mul (hg _ _)).add ((hg _ _).const_mul _)
  · exact ((h1 _).mul (hg _ _)).add ((hg _ _).const_mul _)

theorem cancel {A F G : ℂ → ℂ} (hF : Continuous F) (hG : Continuous G) (hA : ∀ᶠ y in codiscrete ℂ, A y ≠ 0)
    (h : ∀ y, A y * F y = A y * G y) (y : ℂ) : F y = G y :=
  continuous_ext hF.continuousAt hG.continuousAt (hA.mono fun y hy => mul_left_cancel₀ hy (h y))

end Gates

/-! ### One group of sites -/

section Groups
variable {J : Type} (m : J → ℕ) [DecidableEq J] {W : Q.Weights}

/-- The scalars of the two orders of fusion, m = M + n + 1. -/
theorem scalars (ϕ : ℂ → ℂ) (η r : ℂ) (M n : ℕ) : Qs ϕ η (M+n) (r + M*η) * Qs ϕ η (n+1) (r - η) =
    Qs ϕ η (M+(n+1)) (r + ((M:ℂ) - 1)*η) * Qs ϕ η n r := by
  rw [Qs_add M n, Qs_add M (n+1)]
  have e1 : r + M*η + n*η = r + ((M:ℂ) - 1)*η + ((n+1:ℕ):ℂ)*η := by push_cast; ring
  have e2 : r + M*η - M*η = r := by ring
  have e3 : r + ((M:ℂ) - 1)*η - M*η = r - η := by ring
  rw [e1, e2, e3]; ring

theorem s_diff (hW : Physical W) : Differentiable ℂ W.s := fun u => (weight_analytic hW u).differentiableAt

/-- **One group of m sites**: the product of its gates with the auxiliary spin M/2 maps functions that are symmetric in the group
to such functions, and it is divisible by Q*_{m-M}(ξ - y). -/
theorem group_reduced (hW : Physical W) (hw : W.s W.η ≠ 0) (ξ : J → ℂ) {j : J} (hj : 0 < m j) (M : ℕ) :
    ∀ (c : ℂ) (e : ℂ → ℕ → Vector m), (∀ k X, Differentiable ℂ fun y => e y k X) → ∃ g : ℂ → ℕ → Vector m,
      (∀ k X, Differentiable ℂ fun y => g y k X) ∧ ∀ y, ∀ k ≤ M, ∀ x,
        ordered W.s M W.η (shifted W (expand m W.η ξ) M (y + c)) (sites m j) (fun k => lift m (e y k)) k x =
          Qs (phi W) W.η (m j - M) (ξ j - (y + c)) * lift m (g y k) x := by
  induction M with
  | zero =>
    intro c e he
    refine ⟨e, he, fun y k hk x => ?_⟩
    obtain rfl := Nat.le_zero.1 hk
    rw [ordered_zero, Nat.sub_zero, ← site_phi m ξ (phi W) W.η (y + c) j]
    refine congrArg (· * _) (congrArg List.prod (List.map_congr_left fun i _ => ?_))
    rw [Distinct.phi, shifted, Nat.cast_zero, zero_mul, sub_zero]
  | succ M ih =>
    intro c e he
    let u : ℂ → ℂ := fun y => origin m W.η ξ (y + c - M*W.η) j
    have hu : Differentiable ℂ u := by change Differentiable ℂ fun y => (ξ j - (y + c - M*W.η) - m j*W.η)/2; fun_prop
    let e' : Bool → ℂ → ℕ → Vector m := fun b y k => gateF W.s m W.η (u y) j (fun b => e y (k + b.toNat)) b
    have he' : ∀ b k X, Differentiable ℂ fun y => e' b y k X := fun b k X =>
      gate_diff m (s_diff hW) W.zero hu (fun b X => he _ X) j b X
    have hg := fun b => ih (c + W.η) (e' b) (he' b)
    choose g hg H using hg
    set A : ℂ → ℂ := fun y => ((sites m j).map fun i => W.s (shifted W (expand m W.η ξ) (M+1) (y + c) i + M*W.η)).prod with hA
    set T : ℂ → ℕ → (Points m → Bool) → ℂ := fun y => ordered W.s (M+1) W.η (shifted W (expand m W.η ξ) (M+1) (y + c))
      (sites m j) (fun k => lift m (e y k)) with hT
    have hTc : ∀ k x, Differentiable ℂ fun y => T y k x := by
      refine ordered_diff (s_diff hW) (fun i => ?_) (fun k x => he k _) _
      change Differentiable ℂ fun y => (expand m W.η ξ i - (y + c) - ((M+1:ℕ):ℂ)*W.η)/2
      fun_prop
    have eA : ∀ y, A y = Qs (phi W) W.η (m j) (ξ j - (y + c) + ((M:ℂ) - 1)*W.η) := fun y => by
      have h := site_phi m ξ (phi W) W.η (y + c - ((M:ℂ) - 1)*W.η) j
      rw [show ξ j - (y + c - ((M:ℂ) - 1)*W.η) = ξ j - (y + c) + ((M:ℂ) - 1)*W.η by ring] at h
      rw [← h]
      refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
      rw [Distinct.phi, shifted]
      congr 1; push_cast; ring
    have hAn : ∀ᶠ y in codiscrete ℂ, A y ≠ 0 := by
      filter_upwards [vacuum_nonzero hw (expand m W.η ξ) (sites m j) (((M:ℂ) - 1)*W.η - c)] with y hy h
      refine hy ?_
      rw [← h, eA y, vacuum, site_phi m ξ (phi W) W.η _ j]
      congr 1; ring
    have key : ∀ (b : Bool) y, ∀ k ≤ M, ∀ x, A y * T y (k + b.toNat) x =
        Qs (phi W) W.η (m j - 1) (ξ j - (y + c) + M*W.η) *
          (Qs (phi W) W.η (m j - M) (ξ j - (y + c) - W.η) * lift m (g b y k) x) := by
      intro b y k hk x
      have e1 : shifted W (expand m W.η ξ) (M+1) (y + c) = shifted W (expand m W.η ξ) M (y + (c + W.η)) := by
        funext i; unfold shifted; push_cast; ring
      have e2 : (fun i => shifted W (expand m W.η ξ) (M+1) (y + c) i + M*W.η) =
          shifted W (expand m W.η ξ) 1 (y + c - M*W.η) := by
        funext i; unfold shifted; push_cast; ring
      have h1 := ordered_fuse (M := M) (η := W.η) W.zero (weight_law hW) (sites_nodup m j)
        (shifted W (expand m W.η ξ) (M+1) (y + c)) (fun k => lift m (e y k)) b k hk x
      rw [e2] at h1
      refine h1.symm.trans ?_
      have h2 : (fun k => ordered W.s 1 W.η (shifted W (expand m W.η ξ) 1 (y + c - M*W.η)) (sites m j)
          (fun r => lift m (e y (k+r))) b.toNat) = fun k x => scalarF W.s W.η (u y) (m j) * lift m (e' b y k) x := by
        funext k x
        have h3 := restrict_site W.zero (weight_law hW) m (e := fun r => lift m (e y (k+r))) (g := fun b => e y (k + b.toNat))
          (d := 1) (fun b x => (one_mul _).symm) hj (spacing m W ξ (y + c - M*W.η) j) b x
        rw [mul_one] at h3
        exact h3
      rw [h2, ordered_smul, e1, H b y k hk x, scalarF_Qs m ξ W (y + c - M*W.η) j,
        show ξ j - (y + c - M*W.η) = ξ j - (y + c) + M*W.η by ring,
        show ξ j - (y + (c + W.η)) = ξ j - (y + c) - W.η by ring]
    have hq : ∀ (n : ℕ) (a : ℂ), Differentiable ℂ fun y => Qs (phi W) W.η n (ξ j - (y + a)) := fun n a =>
      (Column.Qs_diff (phi_diff hW) n).comp (by fun_prop)
    rcases Nat.lt_or_ge M (m j) with hM | hM
    · obtain ⟨n, hn⟩ : ∃ n, m j = M + (n+1) := ⟨m j - M - 1, by omega⟩
      have key' : ∀ (b : Bool) y, ∀ k ≤ M, ∀ x, T y (k + b.toNat) x =
          Qs (phi W) W.η (m j - (M+1)) (ξ j - (y + c)) * lift m (g b y k) x := fun b y k hk x => by
        refine cancel (G := fun y => Qs (phi W) W.η (m j - (M+1)) (ξ j - (y + c)) * lift m (g b y k) x)
          (hTc _ x).continuous ((hq _ c).continuous.mul (hg b k _).continuous) hAn (fun y => ?_) y
        rw [key b y k hk x, eA y, show m j - 1 = M + n by omega, show m j - M = n + 1 by omega,
          show m j - (M+1) = n by omega, hn, ← mul_assoc, scalars, mul_assoc]
      refine ⟨fun y k => if k ≤ M then g false y k else g true y M, fun k X => ?_, fun y k hk x => ?_⟩
      · by_cases h : k ≤ M
        · simp only [h, ite_true]; exact hg false k X
        · simp only [h, ite_false]; exact hg true M X
      · by_cases h : k ≤ M
        · simp only [h, ite_true]; exact key' false y k h x
        · obtain rfl : k = M + 1 := by omega
          simp only [h, ite_false]; exact key' true y M le_rfl x
    · refine ⟨fun y k X => T y k (unpack m X), fun k X => hTc k _, fun y k hk x => ?_⟩
      rw [show m j - (M+1) = 0 by omega, Qs_zero, one_mul]
      have h1 : ∀ (b : Bool), ∀ k ≤ M, T y (k + b.toNat) x = T y (k + b.toNat) (unpack m (coords m x)) := fun b k hk => by
        refine cancel (hTc _ x).continuous (hTc _ _).continuous hAn (fun y => ?_) y
        rw [key b y k hk x, key b y k hk]
        unfold lift
        rw [coords_unpack]
      by_cases h : k ≤ M
      · exact h1 false k h
      · obtain rfl : k = M + 1 := by omega
        exact h1 true M le_rfl

/-- The product over the groups. -/
theorem blocks_reduced (hW : Physical W) (hw : W.s W.η ≠ 0) (hm : ∀ j, 0 < m j) (ξ : J → ℂ) (M : ℕ) (a : List J)
    {e : ℂ → ℕ → Vector m} (he : ∀ k X, Differentiable ℂ fun y => e y k X) : ∃ g : ℂ → ℕ → Vector m,
      (∀ k X, Differentiable ℂ fun y => g y k X) ∧ ∀ y, ∀ k ≤ M, ∀ x,
        ordered W.s M W.η (shifted W (expand m W.η ξ) M y) (blocks m a) (fun k => lift m (e y k)) k x =
          (a.map fun j => Qs (phi W) W.η (m j - M) (ξ j - y)).prod * lift m (g y k) x := by
  induction a with
  | nil => exact ⟨e, he, fun y k _ x => by simp [ordered, blocks]⟩
  | cons j a ih =>
    obtain ⟨g, hg, H⟩ := ih
    obtain ⟨g', hg', H'⟩ := group_reduced m hW hw ξ (hm j) M 0 g hg
    refine ⟨g', hg', fun y k hk x => ?_⟩
    have h1 := H' y k hk x
    rw [add_zero] at h1
    have h2 : ordered W.s M W.η (shifted W (expand m W.η ξ) M y) (blocks m (j :: a)) (fun k => lift m (e y k)) =
        ordered W.s M W.η (shifted W (expand m W.η ξ) M y) (sites m j)
          (ordered W.s M W.η (shifted W (expand m W.η ξ) M y) (blocks m a) (fun k => lift m (e y k))) := by
      rw [blocks_cons]; exact List.foldr_append
    rw [h2, ordered_congr (H y) _ _ k hk x, ordered_smul, h1, List.map_cons, List.prod_cons]
    ring

/-- **05_column.tex:160-169**: the matrix of the column with the auxiliary spin l/2 is ∏_j Q*_{m_j-l}(ξ_j - y) times an entire
matrix, for sites of any spins m_j/2 > 0 and any arguments ξ_j. -/
theorem matrix_reduced [Fintype J] (hW : Physical W) (hw : W.s W.η ≠ 0) (hm : ∀ j, 0 < m j) (z : ℝ) (ξ : J → ℂ) (a : List J)
    (l : ℕ) : ∃ R : ℂ → Matrix (Config m) (Config m) ℂ, (∀ X Y, Differentiable ℂ fun y => R y X Y) ∧ ∀ (y : ℂ) (w : Vector m),
      column W z (expand m W.η ξ) (blocks m a) l y (lift m w) =
        (a.map fun j => Qs (phi W) W.η (m j - l) (ξ j - y)).prod • lift m ((R y).mulVec w) := by
  classical
  have h := fun (k : ℕ) (Y : Config m) => blocks_reduced m hW hw hm ξ l a
    (e := fun _ k' X => if k' = k then (if X = Y then 1 else 0) else 0) (fun _ _ => differentiable_const _)
  choose g hg H using h
  refine ⟨fun y X Y => twist z l * ∑ k ∈ Finset.range (l+1), Complex.exp z ^ k * g k Y y k X, fun X Y =>
    (Differentiable.fun_sum fun k _ => (hg k Y k X).const_mul _).const_mul _, fun y w => ?_⟩
  funext x
  have h1 : ∀ k : ℕ, slot k (lift m w) = fun k' x =>
      ∑ Y, w Y * lift m (fun X => if k' = k then (if X = Y then 1 else 0) else 0) x := fun k => by
    funext k' x
    by_cases h : k' = k <;> simp [slot, lift, h]
  rw [column, action, Pi.smul_apply, smul_eq_mul]
  have h2 : ∀ k ∈ Finset.range (l+1), Complex.exp z ^ k * ordered W.s l W.η (shifted W (expand m W.η ξ) l y) (blocks m a)
      (slot k (lift m w)) k x = ∑ Y, (a.map fun j => Qs (phi W) W.η (m j - l) (ξ j - y)).prod *
        (Complex.exp z ^ k * g k Y y k (coords m x) * w Y) := fun k hk => by
    rw [h1 k, ordered_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Y _ => ?_
    rw [H k Y y k (Nat.le_of_lt_succ (Finset.mem_range.1 hk)) x]
    unfold lift; ring
  rw [Finset.sum_congr rfl h2, Finset.sum_comm]
  unfold lift Matrix.mulVec dotProduct
  simp only [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun Y _ => Finset.sum_congr rfl fun k _ => by ring

end Groups

/-! ### The column of pairs -/

section Pairs
variable {N : ℕ} {W : Q.Weights}

/-- **(3.22) for the matrix**: the column with N pairs of the dimensions d_i + 1, the centres ζ_i and the displacements δ_i. -/
theorem pairs_reduced (hW : Physical W) (hw : W.s W.η ≠ 0) (d : Fin N → ℕ) (hd : ∀ i, 0 < d i) (z : ℝ) (ζ δ : Variables N)
    (l : ℕ) : ∃ R : ℂ → Matrix (Config (mult d)) (Config (mult d)) ℂ, (∀ X Y, Differentiable ℂ fun y => R y X Y) ∧
      ∀ (y : ℂ) (w : Vector (mult d)),
        column W z (expand (mult d) W.η (centers W.η ζ δ)) (blocks (mult d) (pairs N)) l y (lift (mult d) w) =
          (∏ i, Column.rem (phi W) W.η (d i + 1) (l+1) (ζ i - y) (δ i)) • lift (mult d) ((R y).mulVec w) := by
  obtain ⟨R, hR, H⟩ := matrix_reduced (mult d) hW hw (fun i => hd i.1) z (centers W.η ζ δ) (pairs N) l
  refine ⟨R, hR, fun y w => ?_⟩
  rw [H y w, pairs_two d ζ δ (phi W) W.η (· - l) y]
  refine congrArg (· • _) (Finset.prod_congr rfl fun i _ => ?_)
  unfold Column.rem
  rw [Nat.add_sub_add_right]

/-- **(3.22)** for 𝒯_D(y) = `Frame.q` of any vector, in particular of any eigenline: the quotient by the factors Q*_{d-D}(r) is
entire, for all centres and displacements. -/
theorem entry_reduced (hW : Physical W) (hw : W.s W.η ≠ 0) (d : Fin N → ℕ) (hd : ∀ i, 0 < d i) (z : ℝ) (ζ δ : Variables N)
    (w : Vector (mult d)) (D : ℕ) : ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ y, (pairFrame d W.η ζ δ w).q W z D y =
      g y * ∏ i, Column.rem (phi W) W.η (d i + 1) D (ζ i - y) (δ i) := by
  cases D with
  | zero => exact ⟨0, differentiable_const _, fun y => by rw [Frame.zero]; simp⟩
  | succ l =>
    obtain ⟨R, hR, H⟩ := pairs_reduced hW hw d hd z ζ δ l
    refine ⟨fun y => (R y).mulVec w (distinguished d), Differentiable.fun_sum fun Y _ => (hR _ Y).mul_const _, fun y => ?_⟩
    rw [Frame.succ]
    change column W z (expand (mult d) W.η (centers W.η ζ δ)) (blocks (mult d) (pairs N)) l y (lift (mult d) w)
      (unpack (mult d) (distinguished d)) = _
    rw [H y w, Pi.smul_apply, lift_unpack, smul_eq_mul, mul_comm]

end Pairs

#print axioms ordered_fuse
#print axioms group_reduced
#print axioms matrix_reduced
#print axioms pairs_reduced
#print axioms entry_reduced
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
