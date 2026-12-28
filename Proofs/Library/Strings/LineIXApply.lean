import StringsIX.LineIXChart
import StringsIX.LineIXRational

/-! §6, determination of the line measures. Independent of the choice
of sector and twist. The inputs test the jumps on the horizontal axis
with the origin removed. The conclusion holds on the whole sphere. -/
noncomputable section
namespace XXZ.StringsIX.LineMeasures.Cylinder
open MeasureTheory Set
open scoped AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open scoped Classical
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 900000

local instance : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩
variable {J : Type*} [Countable J]
  {μ : Measure (OnePoint ℂ)} [IsFiniteMeasure μ]
  {u : J → Angle} {l : J → ℕ} {a : Angle}
  {m : J → Measure Base} [∀ j, IsFiniteMeasure (m j)]

def contribution {X : Type*} [AddCommGroup X] (u : J → X) (l : J → ℕ)
    (a z : X) (f : J → ℝ) (j : J) : ℝ :=
  (if z = u j + l j • a then f j else 0) - (if z = u j then f j else 0)

def Jump (μ : Measure (OnePoint ℂ)) (u : J → Angle) (l : J → ℕ)
    (m : J → Measure Base) (a z : Angle) : Prop :=
  ∀ S, MeasurableSet S →
    HasSum (contribution u l a z (fun j => (m j).real S))
      (μ.real ((proj ⁻¹' S) ∩ slice z) - μ.real ((proj ⁻¹' S) ∩ slice (z+a)))

omit [IsFiniteMeasure μ] in
theorem model_mass (hm : (∑' j, l j * m j univ) = μ univ) :
    (Rows.model embed u a l m) univ = μ univ :=
  (Rows.total embed_meas).trans hm

theorem model_finite (hm : (∑' j, l j * m j univ) = μ univ) :
    IsFiniteMeasure (Rows.model embed u a l m) :=
  ⟨by rw [model_mass hm]; exact measure_lt_top _ _⟩

theorem model_jump (hm : (∑' j, l j * m j univ) = μ univ) (z : Angle) :
    Jump (Rows.model embed u a l m) u l m a z := by
  intro S hS
  have he : (∑' j, l j * m j univ) ≠ ⊤ := by rw [hm]; exact measure_ne_top μ _
  exact Rows.endpoints (u:=u) (l:=l) (m:=m) (L:=slice) (π:=proj) (Φ:=embed)
    embed_meas projected measurable embed_mem proj_meas he z a hS

theorem identify_irrational {b : ℝ} (ha : Irrational (b/(2*Real.pi)))
    (hm : (∑' j, l j * m j univ) = μ univ) (q : Angle)
    (he : ∀ j, ∀ i : ℤ, let z := u j + i • (b : Angle)
      z ≠ q → Jump μ u l m (b : Angle) z) :
    μ = Rows.model embed u (b : Angle) l m := by
  let τ : J × ℕ → Angle := fun p => u p.1 + (p.2+1) • (b : Angle)
  let : IsFiniteMeasure (Rows.model embed u (b : Angle) l m) := model_finite hm
  refine LineMeasures.irrational ha cylinder (Set.countable_range τ) measurable disjoint
    (Rows.full embed_meas (MeasurableSet.biUnion (Set.countable_range τ)
      (fun z _ => measurable z)) ?_) (model_mass hm) q ?_
  · intro j i
    filter_upwards with x
    exact Set.mem_iUnion₂.mpr ⟨τ (j,i.val), ⟨_,rfl⟩, (embed_mem _ _ x).mpr rfl⟩
  · rintro _ ⟨⟨j,i⟩,rfl⟩ k
    dsimp only [τ]
    rw [add_assoc,← natCast_zsmul,← add_smul]
    intro h S hS
    exact (he j _ h S hS).unique (model_jump hm _ S hS)

#print axioms model_jump
#print axioms identify_irrational
end XXZ.StringsIX.LineMeasures.Cylinder
end
