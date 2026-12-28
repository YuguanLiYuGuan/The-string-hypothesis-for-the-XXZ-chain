import XXZ.PhaseThreeDiscPairs
import XXZ.PhaseThreeJetGlue

/-! Step 61 §5 and Step 64 §4. One fixed linear combination of
transfer values preserves the central classes and separates their first
derivatives. Choose a finite number of evaluation points before applying
the separating-linear-combination lemma already used for FC1. -/
noncomputable section
open Finset Filter Polynomial
open scoped Topology
namespace XXZ.Step64.Disc
open Step61.Chart.FirstOrder
variable {n k : ℕ} {ι : Type*} [Fintype ι]

theorem finite_separation (v : ι → Fin k → ℂ) :
    ∃ t : ℂ, ∀ i j, (∑ l, t^l.val*v i l)=(∑ l, t^l.val*v j l) → v i=v j := by
  classical
  let S (l : Fin k) := (univ : Finset (ι × ι)).image fun a => v a.1 l - v a.2 l
  obtain ⟨t,ht⟩ := Bethe.exists_separating_linear_combination S (fun _ => 0)
  refine ⟨t,?_⟩
  intro i j eq
  have h := ht (fun l => v i l-v j l)
    (fun l => mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩)
    (by simp only [mul_sub,sum_sub_distrib,eq,sub_self,mul_zero,sum_const_zero])
  exact funext fun l => sub_eq_zero.mp (congrFun h l)

def combination (T : Fin n → ℂ → ℂ → ℂ) (u : Fin k → ℂ) (t : ℂ)
    (i : Fin n) (z : ℂ) := ∑ l, t^l.val*T i z (u l)

variable {a : ℂ} {T : Fin n → ℂ → ℂ → ℂ}

theorem derivative (ha : ∀ i u, AnalyticAt ℂ (fun z => T i z u) a)
    (u : Fin k → ℂ) (t : ℂ) (i : Fin n) :
    deriv (combination T u t i) a =
      ∑ l, t^l.val * deriv (fun z => T i z (u l)) a := by
  unfold combination
  rw [deriv_fun_sum (fun l _ => (ha i (u l)).differentiableAt.const_mul _)]
  exact sum_congr rfl fun l _ => deriv_const_mul _ (ha i (u l)).differentiableAt

theorem select {G : Type*} (p : Fin n → G)
    (ha : ∀ i u, AnalyticAt ℂ (fun z => T i z u) a)
    (hp : ∀ i j, T i a=T j a ↔ p i=p j)
    (hj : ∀ i j, EqualJet a (T i) (T j) → i=j) :
    ∃ (k : ℕ) (u : Fin k → ℂ) (t : ℂ), Separated a p (combination T u t) := by
  classical
  let X (e : Fin n × Bool) : ℂ → ℂ :=
    if e.2 then T e.1 a else fun u => deriv (fun z => T e.1 z u) a
  let I := (Fin n × Bool) × (Fin n × Bool)
  let E := Fintype.equivFin I
  have hy (i : I) : ∃ u, X i.1 u=X i.2 u → X i.1=X i.2 := by
    by_cases h : X i.1=X i.2
    · exact ⟨0,fun _ => h⟩
    obtain ⟨u,hu⟩ := Function.ne_iff.mp h
    exact ⟨u,fun he => (hu he).elim⟩
  choose Y hY using hy
  let u := Y ∘ E.symm
  obtain ⟨t,ht⟩ := finite_separation (fun i l => X i (u l))
  have hs (i j : Fin n × Bool)
      (h : ∑ l, t^l.val * X i (u l) = ∑ l, t^l.val * X j (u l)) : X i = X j := by
    have he := congrFun (ht i j h) (E (i,j))
    exact hY (i,j) (by simpa only [u,Function.comp_apply,E.symm_apply_apply] using he)
  refine ⟨_,u,t,fun i => Finset.analyticAt_fun_sum _ fun l _ =>
    analyticAt_const.mul (ha i (u l)),?_,?_⟩
  · intro i j
    refine ⟨fun h => (hp i j).mp (hs (i,true) (j,true) h),fun h => ?_⟩
    simp only [combination,(hp i j).mpr h]
  intro i j h hm he
  rw [derivative ha,derivative ha] at he
  exact h (hj _ _ ⟨(hp i j).mpr hm,congrFun (hs (i,false) (j,false) he)⟩)

open Step61.Orbit Step60.Fusion
theorem of_branches {G : Type*} {l m d : ℕ} (p : Fin n → G)
    (hn : 0 < l) (hm : 2 ≤ m) (hd : d.Coprime m)
    {P : Fin n → ℂ → ℂ[X]} {A : ℂ[X]} {V : Fin n → ℂ[X]}
    (hb : ∀ i, Branch l (angle d m) (P i) (T i))
    (ho : ∀ i, AtAngle l m d 0 1 A (P i (angle d m)) (V i))
    (hi : Function.Injective (fun i => (P i (angle d m),V i)))
    (hp : ∀ i j, T i (angle d m)=T j (angle d m) ↔ p i=p j) :
    ∃ (k : ℕ) (u : Fin k → ℂ) (t : ℂ), Separated (angle d m) p (combination T u t) := by
  apply select p (fun i => (hb i).regular) hp
  intro i j he
  have ht := separates hn hm hd (hb i) (hb j) (ho i) (ho j) he
  exact hi (Prod.ext ht.1 ht.2)

end XXZ.Step64.Disc

