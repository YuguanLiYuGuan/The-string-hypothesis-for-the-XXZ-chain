import XXZ.Paper93BHQAxis
import XXZ.Paper93BHSAxis

/-! Use the same filled homogeneous coefficient matrices as in A.1.
Although the companion can have poles, no regularity of that
polynomial is imposed at the central angle. -/
noncomputable section
open Filter Polynomial Complex Matrix
open scoped Topology
namespace XXZ.Paper93B.HQ
open Step33 Step37 Step37.FcWronskian Step61.Fixed.Comparison Step61.Site
  Step61.Site.Fusion Step65.Det
variable {n : ℕ} {α : ℂ} {P S : Formula n}

theorem same_first (hP : UnscaledRead P) (hS : UnscaledRead S) (j : Fin n) :
    HS.first P 0 j = HS.first S 0 j := by
  funext z
  apply Matrix.ext
  intro s t
  have he : (fun w => recovered P (w,0) (.inl j) s t) =ᶠ[𝓝[≠] z]
      (fun w => recovered S (w,0) (.inl j) s t) :=
    ((hP.real (.inl j)).unique (hS.real (.inl j)) z).mono fun _ e =>
      congrArg (fun M : FcMat n => M s t) e
  exact congrArg Filter.lim (Filter.map_congr he)

theorem first_center (hn : 1 ≤ n) (hP : UnscaledRead P) (α : ℂ) (j : Fin n) :
    AtCenter α (fun p : Line n => p.w (.inl j)) (HS.first P 0 j) := by
  obtain ⟨S,hS,he,ha⟩ := HS.actual hn
  rw [same_first hP hS]
  have hθ : ∀ i, ‖(0:FcSite n) i‖ ≤ 1/8 := fun _ => by norm_num
  have hb (z : ℂ) := (ha 0 hθ j).1 z (Set.mem_univ z)
  have hc (z : ℂ) (s t : Word n) := Step65.Station.analytic_entry (hb z) s t
  refine ⟨⟨fun s t z => (hc z s t).meromorphicAt,?_⟩,hc α⟩
  intro p
  have hp : Pivots n p.η := HS.off_axis n (by simpa using p.pos.ne')
  rw [HS.first_eq (he p.η hp 0)]
  exact (hS.real (.inl j)).2 p

theorem actual_det_root (hn : 1 ≤ n) (hP : UnscaledRead P) (hi : α.re = 0)
    {r : ℂ} (hr : (evaluate n n 1 (fun j => HS.first P 0 j α) r).det = 0) :
    ‖r‖ ≤ (16*(4*Real.exp 4))*(n:ℝ)^2 :=
  det_root hn hi (first_center hn hP α) hr

theorem actual_scalar_root (hn : 1 ≤ n) (hP : UnscaledRead P) (hi : α.re = 0)
    {x : Word n → ℂ} (hx : x ≠ 0) {a : Fin n → ℂ}
    (ha : ∀ j, HS.first P 0 j α *ᵥ x = a j • x)
    {r : ℂ} (hr : (input n 1 a).IsRoot r) :
    ‖r‖ ≤ (16*(4*Real.exp 4))*(n:ℝ)^2 :=
  scalar_root hn hi (first_center hn hP α) hx ha hr

/-- The same formula works for every angle, and its columns span the
physical sector at each one. The constant is independent of both n and α. -/
theorem all_angles (hn : 1 ≤ n) :
    ∃ P : Formula n, UnscaledRead P ∧ ∀ α : ℂ, α.re = 0 →
      (∃ (U : FcMat n) (a : Word n → Fin n → ℂ), U.det ≠ 0 ∧
        (∀ i j, HS.first P 0 j α *ᵥ (fun k => U k i) = a i j • (fun k => U k i)) ∧
        ∀ i (z : ℂ), ‖z‖=(4*(n:ℝ))^2 →
          ‖(input n 1 (a i)).eval (Step65.Orbits.Annulus.x z)‖ ≤ bound n) ∧
      ∀ r : ℂ, (evaluate n n 1 (fun j => HS.first P 0 j α) r).det = 0 →
        ‖r‖ ≤ (16*(4*Real.exp 4))*(n:ℝ)^2 := by
  obtain ⟨P,hP⟩ := unscaled_read n
  exact ⟨P,hP,fun α hi => ⟨frame_circle hn hi (first_center hn hP α),
    fun _ hr => actual_det_root hn hP hi hr⟩⟩

end XXZ.Paper93B.HQ
