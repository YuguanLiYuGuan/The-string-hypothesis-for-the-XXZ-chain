import XXZ.Paper93BOmitted
import XXZ.Paper93BRetained
/-! 93B §8.1. Removing the rational-node factors under the D n²
normalization, with an explicit error bound for both omissions. -/
noncomputable section
open Polynomial Filter Finset Real
open scoped Topology
namespace XXZ.Paper93B.Rational
open Step65 Step65.Ray Step70 Step70.Poles Arithmetic PhaseThreeCount
open Integrality
variable {n s p : ℕ}

theorem free_bound (hn : 2 ≤ n) :
    |Real.log ‖(holes n).eval 0‖ / Near.W n| ≤
    (5/2)*(Real.log 4+4*Real.log n)/Real.sqrt n := by
  rw [free hn]
  simpa [Angle.node] using (rem_bound (n:=n) (s:=2) (p:=1)
    (mem_Icc.mpr ⟨le_rfl,hn⟩) (by decide))

theorem endpoint_log (hs : 2 ≤ s) (hp : p ∈ Angle.numerators s) :
    Real.log (4/(4-(Angle.node s p)^2)) =
      -2*Real.log (Real.sin (Real.pi*((p:ℝ)/s))) := by
  have hx := Angle.interior hs hp
  have ht : 0 < 4-(Angle.node s p)^2 := by
    nlinarith [mul_pos (show 0 < Angle.node s p + 2 by linarith [hx.1])
      (show 0 < 2 - Angle.node s p by linarith [hx.2])]
  obtain ⟨h₀,h₁,_⟩ := Angle.valid hs hp
  have ha : (p:ℝ)/s ∈ Set.Ioo (0:ℝ) 1 := by
    exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by exact_mod_cast h₁)⟩
  have h := log_end ha
  have e : 2*point ((p:ℝ)/s) = Angle.node s p := by
    rw [point, Angle.node, ←mul_div_assoc, mul_comm Real.pi]
  rw [e,abs_of_neg (by linarith : (Angle.node s p)^2-4 < 0),neg_sub] at h
  rw [Real.log_div (by norm_num) ht.ne',h]
  ring

def averageLeading (n p s : ℕ) := Real.log ‖principalRatio n s p‖ / Near.W n

theorem explicit_error (hs : s ∈ Icc 2 n) (hp : p ∈ Angle.numerators s) :
    |Gfinite n ((p:ℝ)/s) - averageLeading n p s -
      (endpointPower n:ℝ) / Near.W n * (-2*Real.log (Real.sin (Real.pi*((p:ℝ)/s))))| ≤
    2*((5/2)*(Real.log 4+4*Real.log n)/Real.sqrt n) := by
  have hl := (mem_Icc.mp hs).1
  have hn := hl.trans (mem_Icc.mp hs).2
  have eq := congrArg (· / Near.W n) (exact_log hs hp)
  rw [mul_div_cancel_left₀ _ (Near.W_pos n hn).ne',endpoint_log hl hp] at eq
  rw [eq,averageLeading]
  set A := Real.log ‖principalRatio n s p‖
  set B := -2*Real.log (Real.sin (Real.pi*((p:ℝ)/s)))
  set C := Real.log ‖(holes n).eval 0‖
  set X := Real.log ‖(remDen n s).eval (Angle.node s p:ℂ)‖
  have line : (A+(endpointPower n:ℝ)*B-C+X)/Near.W n - A/Near.W n -
      (endpointPower n:ℝ)/Near.W n*B = X/Near.W n-C/Near.W n := by ring
  rw [line, two_mul]
  exact (abs_sub _ _).trans (add_le_add (rem_bound hs hp) (free_bound hn))

theorem comparison (hs : 2 ≤ s) (hp : p ∈ Angle.numerators s) :
    Tendsto (fun n => Gfinite n ((p:ℝ)/s) -
      (-2*Real.log (Real.sin (Real.pi*((p:ℝ)/s))) + averageLeading n p s))
        atTop (𝓝 0) := by
  let B := -2*Real.log (Real.sin (Real.pi*((p:ℝ)/s)))
  have he : Tendsto (fun n => Gfinite n ((p:ℝ)/s) - averageLeading n p s -
      (endpointPower n:ℝ) / Near.W n * B) atTop (𝓝 0) := by
    have hz := far_zero.const_mul 2
    rw [mul_zero] at hz
    refine squeeze_zero_norm' ?_ hz
    filter_upwards [eventually_ge_atTop s] with n hn
    rw [Real.norm_eq_abs]
    exact explicit_error (mem_Icc.mpr ⟨hs,hn⟩) hp
  have hu := he.add ((endpoint_tendsto.mul_const B).sub (tendsto_const_nhds (x:=B)))
  rw [one_mul,sub_self,zero_add] at hu
  exact hu.congr fun n => by dsimp [B]; ring

theorem rational_limit (hs : 2 ≤ s) (hp : p ∈ Angle.numerators s)
    {f : ℕ → ℝ} {A : ℝ}
    (df : Tendsto (fun n => averageLeading n p s - f n) atTop (𝓝 0))
    (hf : Tendsto (fun n => -2*Real.log (Real.sin (Real.pi*((p:ℝ)/s))) + f n)
      atTop (𝓝 A)) :
    Tendsto (fun n => Gfinite n ((p:ℝ)/s)) atTop (𝓝 A) := by
  have hm := ((comparison hs hp).add df).add hf
  rw [zero_add,zero_add] at hm
  exact hm.congr fun n => by ring

end XXZ.Paper93B.Rational

