import XXZ.Finite
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix

/-! The creation matrix divided by sinh η is evaluated at η = 0.
The lowering operators on the full spin space are multiplied before
restriction to the sector. No division is made at η = 0.
Sector is XXZ.Finite.Sector (namespace XXZ). -/
noncomputable section
open Filter Matrix
open scoped Topology
namespace XXZ.AnnalsGibbs.Q.Generic

variable {L M : ℕ}
abbrev Op (L : ℕ) := Matrix (Finset (Fin L)) (Finset (Fin L)) ℂ

def lower (i : Fin L) : Op L :=
  Matrix.of fun s t => if i ∈ t then 0 else (Pi.single (insert i t) 1 : Finset (Fin L) → ℂ) s

theorem lower_single {i : Fin L} {s : Finset (Fin L)} (h : i ∉ s) :
    lower i *ᵥ Pi.single s 1 = Pi.single (insert i s) 1 := by
  rw [mulVec_single_one]
  ext t
  simp [lower,h]

theorem product_lower {I : Type} (j : I ↪ Fin L) (c : I → ℂ) (l : List I) (h : l.Nodup) :
    (l.map (fun i => c i • lower (j i))).prod *ᵥ Pi.single ∅ 1 =
      (l.map c).prod • Pi.single (l.map j).toFinset 1 := by
  induction l with
  | nil => simp only [List.map_nil,List.prod_nil,List.toFinset_nil,one_mulVec,one_smul]
  | cons i l ih =>
    have hn : j i ∉ (l.map j).toFinset := by
      intro hi
      obtain ⟨k,hk,he⟩ := List.mem_map.mp (List.mem_toFinset.mp hi)
      exact (List.nodup_cons.mp h).1 (j.injective he ▸ hk)
    simp only [List.map_cons,List.prod_cons,List.toFinset_cons]
    rw [← mulVec_mulVec,ih (List.nodup_cons.mp h).2,smul_mulVec,mulVec_smul,
      lower_single hn,mul_smul]

def vector (s : Sector L M) (C : s.val → Op L) (t : Sector L M) : ℂ :=
  ((Finset.univ.toList.map C).prod *ᵥ Pi.single ∅ 1) t.val

theorem vector_lower (s : Sector L M) (c : s.val → ℂ) :
    vector s (fun i => c i • lower i.val) = (∏ i, c i) • Pi.basisFun ℂ (Sector L M) s := by
  let j : s.val ↪ Fin L := ⟨Subtype.val,Subtype.val_injective⟩
  have he : (Finset.univ.toList.map j).toFinset = s.val := by
    ext i
    simp only [List.mem_toFinset,List.mem_map,Finset.mem_toList,Finset.mem_univ,true_and]
    exact ⟨fun ⟨k,hk⟩ => hk ▸ k.property,fun hi => ⟨⟨i,hi⟩,rfl⟩⟩
  funext t
  unfold vector
  have hh := product_lower j c Finset.univ.toList (Finset.nodup_toList _)
  rw [he,Finset.prod_map_toList] at hh
  change ((Finset.univ.toList.map fun i => c i • lower (j i)).prod *ᵥ Pi.single ∅ 1) t.val = _
  rw [hh]
  simp [Pi.basisFun_apply,Pi.single_apply,Subtype.ext_iff]

theorem vector_continuous (s : Sector L M) : Continuous (vector s) := by
  have hp (l : List s.val) : Continuous (fun C : s.val → Op L => (l.map C).prod) := by
    induction l with
    | nil => exact continuous_const
    | cons i l ih => exact (continuous_apply i).mul ih
  exact continuous_pi fun t => (continuous_apply t.val).comp
    ((hp Finset.univ.toList).matrix_mulVec continuous_const)

variable {X : Type} [TopologicalSpace X] {x : X}

/-- All subsets work on one neighbourhood, including the empty product. -/
theorem vectors_independent
    (C : ∀ s : Sector L M, X → s.val → Op L)
    (hc : ∀ s, ContinuousAt (C s) x)
    (hz : ∀ s i, ∃ a : ℂ, a ≠ 0 ∧ C s x i = a • lower i.val) :
    ∀ᶠ t in 𝓝 x, LinearIndependent ℂ (fun s => vector s (C s t)) := by
  choose c hn he using hz
  have h0 : LinearIndependent ℂ (fun s => vector s (C s x)) := by
    let d := fun s => Units.mk0 (∏ i, c s i) (Finset.prod_ne_zero_iff.mpr fun i _ => hn s i)
    have hi := (Pi.basisFun ℂ (Sector L M)).linearIndependent.units_smul d
    have hEq : (fun s => vector s (C s x)) =
        fun s => (d s : ℂ) • Pi.basisFun ℂ (Sector L M) s := by
      funext s
      rw [funext (he s),vector_lower]
      rfl
    rw [hEq]
    exact hi
  have ht : ContinuousAt (fun t s => vector s (C s t)) x :=
    continuousAt_pi.mpr fun s => (vector_continuous s).continuousAt.comp (hc s)
  exact ht.tendsto.eventually h0.eventually

#print axioms lower_single
#print axioms product_lower
#print axioms vector_lower
#print axioms vector_continuous
#print axioms vectors_independent
end XXZ.AnnalsGibbs.Q.Generic
