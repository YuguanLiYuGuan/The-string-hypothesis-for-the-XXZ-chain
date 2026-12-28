import XXZ.PhaseThreeFree
import XXZ.PhaseThreeFreeSlots

/-! The coefficient in step 60, free point (9), after each embedding
of the coefficient field. The test matrices are those defined over
the ring of integers, with no change of their normalization. -/
noncomputable section
open Polynomial Matrix NumberField Filter
namespace XXZ.Step60.Free
open Step33 Step34 Step37

variable {n c : ℕ} {p : Pairing n} {K : Type} [Field K] [NumberField K]

def embedded (τ : K →+* ℂ) : (𝓞 K) →+* ℂ := τ.comp (algebraMap (𝓞 K) K)

private theorem embed_test (τ : K →+* ℂ) (s b t : List (𝓞 K)) :
    (mapRingHom τ).mapMatrix (extendTest K (test n s b t)) =
    actualTest n (s.map (embedded τ)) (b.map (embedded τ)) (t.map (embedded τ)) := by
  let φ := ((mapRingHom τ).mapMatrix (m := Word n)).comp (extendTest K)
  have hφ (U : Square n (𝓞 K)) (i j) : φ U i j = (U i j).map (embedded τ) := by
    change ((U i j).map (algebraMap (𝓞 K) K)).map τ = _
    rw [Polynomial.map_map]
    rfl
  have ha (x : 𝓞 K) : φ (A n x) = actual n (embedded τ x) := by
    apply Matrix.ext
    intro i j
    rw [hφ,A,actual,Matrix.map_apply,Matrix.map_apply,←transferOver_map (embedded τ)]
    change (mapRingHom (embedded τ)) ((transferOver n (𝓞 K) i j).eval (C x)) = _
    rw [←eval_map_apply,coe_mapRingHom,map_C]
  have hd (x : 𝓞 K) : φ (dA n x) = spectral n (embedded τ x) := by
    apply Matrix.ext
    intro i j
    rw [hφ,dA,spectral,Matrix.map_apply,Matrix.map_apply,Matrix.map_apply,Matrix.map_apply,
      ←transferOver_map (embedded τ)]
    change (mapRingHom (embedded τ)) ((derivative (transferOver n (𝓞 K) i j)).eval (C x)) = _
    rw [←eval_map_apply,coe_mapRingHom,map_C,derivative_map]
  change φ (test n s b t) = _
  simp only [test,actualTest,map_mul,map_list_prod,List.map_map,Function.comp_def,
    map_pow,ha,hd,map_neg,pairM]

def testOrder (t : Word n → List (𝓞 K)) := 2 * ∑ j, (t j).length

def entryMatrix (F : FreeFrame p) (τ : K →+* ℂ)
    (s b t : Word n → List (𝓞 K)) : Matrix (Word n) (Word n) ℂ :=
  Matrix.of fun j i => F.entry i ((s j).map (embedded τ)) ((b j).map (embedded τ))
    ((t j).map (embedded τ))

theorem embedded_gram (F : FreeFrame p) (τ : K →+* ℂ)
    (s b t : Word n → List (𝓞 K)) (hb : ∀ j, (t j).Sublist (b j))
    (hz : ∀ j, ∀ z ∈ t j, ∃ a, SpectralPoint p a (embedded τ z)) :
    (∀ r < testOrder t, (testGram s b t).coeff r = 0) ∧
    τ ((testGram s b t).coeff (testOrder t)) = (entryMatrix F τ s b t).det ^ 2 := by
  have h := F.actual_gram
    (fun j => (s j).map (embedded τ)) (fun j => (b j).map (embedded τ))
    (fun j => (t j).map (embedded τ)) (fun j => (hb j).map _) (by
      intro j x hx
      obtain ⟨z,he,rfl⟩ := List.mem_map.mp hx
      exact hz j z he)
  have ht : (testGram s b t).map τ = traceGram (fun j => actualTest n
      ((s j).map (embedded τ)) ((b j).map (embedded τ)) ((t j).map (embedded τ))) := by
    rw [testGram,← grm_traceGram_mapPoly]
    exact congrArg traceGram (funext fun j => embed_test τ (s j) (b j) (t j))
  simp only [List.length_map,←ht,coeff_map] at h
  exact ⟨fun r hr => τ.injective ((h.1 r hr).trans (map_zero τ).symm),h.2⟩

end XXZ.Step60.Free
