import XXZ.PhaseFourSiteFrame
import XXZ.PhaseFourSiteRegular

/-! The local matrix comes from the same meromorphic continuation on
every line. Representatives chosen on different columns agree as germs
because they have the same action on the entire positive real spectrum. -/
noncomputable section
open Polynomial Matrix Complex Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step61.Site
open Step33 Step34 Step37 FcWronskian Step60.Fusion Orbit Chart Arithmetic.Axis
  Fixed.Comparison

variable {n d m : ℕ} {α : ℂ} {v : ℂ → Word n → ℂ} {f : Line n → ℂ}
  {a b : ℂ → ℂ} {U : Mat n} {H : ℂ → Sq n ℂ}

theorem Related.congr (h : Related α v f a) (he : a =ᶠ[𝓝[≠] α] b) : Related α v f b := by
  obtain ⟨ha,M,hm,hr,hs⟩ := h
  refine ⟨ha.congr he,M,hm,hr,?_⟩
  filter_upwards [he,hs] with z hz hs'
  rw [←hz,hs']

def RealAction (f : Line n → ℂ) (M : ℂ → Sq n ℂ) :=
  Entries M ∧ ∀ p : Line n, M p.η *ᵥ p.v = f p • p.v

theorem RealAction.unique {M N : ℂ → Sq n ℂ} (hM : RealAction f M)
    (hN : RealAction f N) (α : ℂ) : M =ᶠ[𝓝[≠] α] N := by
  have he : Entries (fun z => M z-N z) := fun i j => (hM.1 i j).sub (hN.1 i j)
  exact (matrix_zero he (fun p => by rw [sub_mulVec,hM.2,hN.2,sub_self]) α).mono
    (fun _ hz => sub_eq_zero.mp hz)

def localMatrix (H : ℂ → Sq n ℂ) (a : Word n → ℂ → ℂ) (z : ℂ) :=
  along H z * diagonal (fun i => a i z) * (along H z)⁻¹

theorem matrix_analytic (h : PhysicalFrame (center d m) U H) {a : Word n → ℂ → ℂ}
    (ha : ∀ i, AnalyticAt ℂ (a i) (angle d m)) : Entry (localMatrix H a) (angle d m) := by
  let α := angle d m
  have hw : AnalyticAt ℂ (along H) α := Bethe.matrix_analyticAt_of_entries h.regular
  have hi : AnalyticAt ℂ (fun z => (along H z)⁻¹) α := by
    simp only [Matrix.nonsing_inv_eq_ringInverse]
    exact (analyticAt_inverse (𝕜:=ℂ) ((Matrix.isUnit_iff_isUnit_det _).mpr
      h.unit.self_of_nhds).unit).comp_of_eq (f:=along H) hw rfl
  have hh : Entry (fun z => (along H z)⁻¹) α := fun i j =>
    ((Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap.analyticAt _).comp hi
  have he : Entry (fun z => diagonal (fun i => a i z)) α := by
    intro i j
    by_cases hij : i = j
    · subst j; simp only [diagonal_apply_eq]; exact ha i
    simp only [diagonal_apply_ne _ hij]; exact analyticAt_const
  exact (h.regular.mul he).mul hh

structure Recovered (H : ℂ → Sq n ℂ) (α : ℂ) (f : Line n → ℂ)
    (a : Word n → ℂ → ℂ) : Prop where
  regular : Entry (localMatrix H a) α
  continuation : ∃ M : ℂ → Sq n ℂ, RealAction f M ∧ M =ᶠ[𝓝[≠] α] localMatrix H a
  action : ∀ᶠ z in 𝓝 α, localMatrix H a z * along H z =
    along H z * diagonal (fun i => a i z)

theorem recover_matrix (h : PhysicalFrame (center d m) U H) {a : Word n → ℂ → ℂ}
    (ha : ∀ i, AnalyticAt ℂ (a i) (angle d m))
    (hr : ∀ i, Related (angle d m) (column H i) f (a i)) :
    Recovered H (angle d m) f a := by
  obtain ⟨k⟩ := Fintype.card_pos_iff.mp
    (show 0 < Fintype.card (Word n) by rw [sector_card];exact Nat.choose_pos (by omega))
  obtain ⟨_,M,hm,hf,-⟩ := hr k
  have hM : RealAction f M := ⟨hm,hf⟩
  have he (i : Word n) : ∀ᶠ z in 𝓝[≠] angle d m, M z *ᵥ column H i z =
      a i z • column H i z := by
    obtain ⟨_,N,hn,hg,hg'⟩ := hr i
    filter_upwards [hM.unique (N:=N) ⟨hn,hg⟩ _,hg'] with z hz hx
    rw [hz,hx]
  refine ⟨matrix_analytic h ha,⟨M,hM,?_⟩,?_⟩
  · filter_upwards [eventually_all.mpr he,h.unit.filter_mono nhdsWithin_le_nhds] with z hz hn
    have he' : M z * along H z = along H z * diagonal (fun i => a i z) := by
      apply Matrix.ext
      intro j i
      rw [mul_diagonal]
      exact (congrFun (hz i) j).trans (mul_comm _ _)
    rw [localMatrix,←he',Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hn,mul_one]
  filter_upwards [h.unit] with z hz
  rw [localMatrix,Matrix.mul_assoc _ (along H z)⁻¹,Matrix.nonsing_inv_mul _ hz,mul_one]

theorem scaled_related {w : ℂ → Index n → ℂ} {A B : ℂ → ℂ[X]}
    (hw : Coordinates (angle d m) v w)
    (he : ∀ᶠ z in 𝓝[≠] angle d m, A z = Q n (w z) ∧ B z = C (δ m z) * FcWronskian.T n (w z))
    (j : Fin n) :
    Related (angle d m) v (fun p => p.w (.inl j)) (fun z => (A z).coeff j.val) ∧
    Related (angle d m) v (fun p => δ m p.η * p.w (.inr j)) (fun z => (B z).coeff j.val) := by
  have hd : Meromorphic (δ m) := by
    intro z
    exact (show AnalyticAt ℂ (fun t => (sinh (m*t))) z by fun_prop).meromorphicAt.div
      (analyticAt_sinh.meromorphicAt)
  refine ⟨(hw (.inl j)).congr ?_,((Related.scalar v _ hd).mul (hw (.inr j))).congr ?_⟩
  · filter_upwards [he] with z hz
    rw [hz.1,Q,input_low];rfl
  filter_upwards [he] with z hz
  rw [hz.2,coeff_C_mul,FcWronskian.T,input_low];rfl

end XXZ.Step61.Site
