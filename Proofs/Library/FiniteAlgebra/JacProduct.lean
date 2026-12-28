import XXZ.PhaseThreeJacRoots

/-! Step 61 §6. Product over the actual fibre, with no ordering chosen
in the theorem. Its value at an exceptional parameter is immaterial
for meromorphic order, which only uses the punctured neighbourhood. -/
noncomputable section
open Polynomial Complex Filter Finset
open scoped Topology Classical
namespace XXZ.Step61.Chart.Jac
open Step37 FcWronskian Step60.Fusion Orbit Auxiliary Nearby
variable {n m d : ℕ} {y : Limit.Point n}

abbrev Fibre (y : Limit.Point n) (z : ℂ) :=
  {x : Values n 0 // original n z x = Limit.segment n n 0 y}

def product (y : Limit.Point n) (z : ℂ) : ℂ :=
  if h : Finite (Fibre y z) then
    letI := Fintype.ofFinite (Fibre y z)
    ∏ u : Fibre y z, origJ n z u.val
  else 0

theorem label_card (hy : UnitCount.Counts m d y) [Fintype (Glue.Label m d 0 y)] :
    Fintype.card (Glue.Label m d 0 y) = (2*n).choose n := by
  have hi : Icc 0 (n/m) = range (n/m+1) := by ext; simp [Nat.lt_succ_iff]
  have hh := hy.triangular 0 (Nat.zero_le _)
  rw [hi] at hh
  have he := hy.sum_model 0 (fun _ => 1)
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one,add_zero] at he
  simp only [tsub_zero,zero_mul] at hh
  have : (Fintype.card (Glue.Label m d 0 y) : ℤ) = (2*n).choose n := by
    rw [he,←hh]
    push_cast
    exact sum_congr rfl fun i _ => mul_comm _ _
  exact_mod_cast this

theorem product_value {A : Type} [Fintype A] {z : ℂ}
    (hf : Nonempty (Fibre y z ≃ Fin ((2*n).choose n)))
    (ha : Fintype.card A = (2*n).choose n)
    {f : A → Values n 0} (hi : Function.Injective f)
    (he : ∀ a : A, original n z (f a) = Limit.segment n n 0 y) :
    product y z = ∏ a, origJ n z (f a) := by
  obtain ⟨e⟩ := hf
  letI : Finite (Fibre y z) := Finite.of_injective _ e.injective
  letI := Fintype.ofFinite (Fibre y z)
  let j : A → Fibre y z := fun a => ⟨f a,he a⟩
  have hinj : Function.Injective j := fun a b h => hi (congrArg Subtype.val h)
  have hc : Fintype.card A = Fintype.card (Fibre y z) := by
    rw [ha,Fintype.card_congr e,Fintype.card_fin]
  let l := Equiv.ofBijective j ((Fintype.bijective_iff_injective_and_card j).mpr ⟨hinj,hc⟩)
  rw [product,dite_eq_left (by infer_instance)]
  exact (Fintype.prod_equiv l _ _ fun _ => rfl).symm

theorem product_order (hm : 2 ≤ m) (hd : d.Coprime m) (hy : UnitCount.Counts m d y)
    (hf : ∀ᶠ z in 𝓝[≠] angle d m, Nonempty (Fibre y z ≃ Fin ((2*n).choose n)))
    (hsep : ∀ {b b' : Glue.Label m d 0 y} {f g : ℂ → Values n 0},
      Represents m d b f → Represents m d b' g → b ≠ b' →
      ∀ᶠ z in 𝓝[≠] angle d m, f z ≠ g z) :
    MeromorphicAt (product y) (angle d m) ∧
    meromorphicOrderAt (product y) (angle d m) =
      (PhaseThreeCount.orderSum n m : WithTop ℤ) := by
  letI := hy.modelType 0
  choose f hf₁ hf₂ hf₃ hf₄ using solution hm hd hy
  have hi : ∀ᶠ z in 𝓝[≠] angle d m, Function.Injective (fun b => f b z) := by
    have hh : ∀ᶠ z in 𝓝[≠] angle d m, ∀ a b, f a z = f b z → a=b := by
      refine eventually_all.mpr fun a => eventually_all.mpr fun b => ?_
      by_cases h : a=b
      · exact Eventually.of_forall fun _ _ => h
      exact (hsep (hf₁ a) (hf₁ b) h).mono fun _ h' he => (h' he).elim
    exact hh.mono fun _ h _ _ => h _ _
  have he : product y =ᶠ[𝓝[≠] angle d m] fun z => ∏ b, origJ n z (f b z) := by
    filter_upwards [hf, hi, eventually_all.mpr hf₂] with z hz hz' hz''
    exact product_value hz (label_card hy) hz' hz''
  refine ⟨(MeromorphicAt.meromorphicAt_congr he).mpr (.fun_prod (fun b _ => hf₃ b)), ?_⟩
  rw [meromorphicOrderAt_congr he,meromorphicOrderAt_fun_prod (fun b _ => hf₃ b),←hy.model_pole]
  exact (sum_congr rfl fun b _ => hf₄ b).trans
    (map_sum (WithTop.addHom : ℤ →+ WithTop ℤ)
      (fun b : Glue.Label m d 0 y => -((m:ℤ)-2)*b.1.val) univ).symm

end XXZ.Step61.Chart.Jac

